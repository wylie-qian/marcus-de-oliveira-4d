"""Check and render the two canonical seven-contact child proofs."""

from argparse import ArgumentParser
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

from OriginalEntries import source_for
from SevenContactSources import REDUCTION as CONTACT_REDUCTION
from standalone.proof_syntax import standard
from standalone.source import selected_modules
from verify import ALLOWED, FC, HERE, check_pins, dependency_order


REDUCTION = CONTACT_REDUCTION + '.H2.R1'
NAMESPACE = 'OMA.R_' + REDUCTION.replace('.', '_')
REGISTRY_MODULE = 'OMAReductions.' + NAMESPACE.removeprefix('OMA.')
NORMALIZE = 'CanonicalContactNormalization'
ROW_MODULES = ('CompactSupportCoverCertified', 'SixVerifiedBudgets')
NORMALIZE_ROOT = f'OMA.MDO4.{NORMALIZE}.normalize'
BUDGET_ROOTS = (f'OMA.MDO4.{NORMALIZE}.from_budget',
                'OMA.MDO4.CompactSupportCoverCertified.canonical_of_rows',
                'OMA.MDO4.SixVerifiedBudgets.budgetOn_all')


def stage_sources(package, checked, modules):
    package.mkdir(parents=True, exist_ok=True)
    for module in dependency_order(modules):
        path = package / (module + '.lean')
        expected = source_for(module)
        if module == NORMALIZE:
            path.write_text(expected, encoding='utf8', newline='\n')
            continue
        previous = checked / 'MDO4' / path.name
        if previous.read_text(encoding='utf8') != expected:
            raise ValueError('Source mismatch in ' + module)
        for ext in ('.lean', '.olean'):
            dest = path.with_suffix(ext)
            link = previous.with_suffix(ext)
            if not dest.exists():
                os.link(link, dest)
            elif not link.samefile(dest) and link.read_bytes() != dest.read_bytes():
                raise ValueError('Build mismatch in ' + module)


def audit_entry(lean, env, output, entry, imports, suffix):
    source = output / ('Check' + suffix + '.lean')
    source.write_text(f'import {REGISTRY_MODULE}\n{imports}\n/-! The exact registry type for this child. -/\n\n{entry}\n'
                      f'example : _root_.{NAMESPACE}.{suffix} := _root_.OMA.solution\n'
                      '#print axioms OMA.solution\n', encoding='utf8', newline='\n')
    proc = subprocess.run([*lean, str(source)], cwd=FC, env=env, text=True,
                          encoding='utf8', stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (output / ('axioms-' + suffix + '.log')).write_text(proc.stdout, encoding='utf8', newline='\n')
    report = re.findall(r"'OMA\.solution' depends on axioms:\s*\[([^]]+)\]", proc.stdout)
    pure = "'OMA.solution' does not depend on any axioms" in proc.stdout
    axioms = {name.strip() for name in report[0].split(',')} if report else set()
    if proc.returncode or len(report) + int(pure) != 1 or axioms - ALLOWED:
        raise ValueError('Unexpected entry audit\n' + proc.stdout)
    print(proc.stdout.strip(), flush=True)


def render(checked, output, step, ordinary):
    check_pins()
    full = step == 'budget'
    suffix = 'H2' if full else 'H1'
    modules = (NORMALIZE, *ROW_MODULES) if full else (NORMALIZE,)
    roots = BUDGET_ROOTS if full else (NORMALIZE_ROOT,)
    entry = f'theorem OMA.solution : {NAMESPACE}.{suffix} :=\n  ' + roots[0] + '\n'
    if full:
        entry += f'    ({roots[1]} {roots[2]})\n'
    imports = ''.join('import MDO4.' + module + '\n' for module in modules)

    build = output / 'build'
    package = build / 'MDO4'
    stage_sources(package, checked, modules)
    env = {**os.environ, 'MDO4_INVENTORY_DIR': str(output)}
    env.pop('LEAN_PATH', None)
    search = subprocess.check_output(['lake', 'env', sys.executable, '-c', 'import os; print(os.environ["LEAN_PATH"])'],
                                     cwd=FC, env=env, text=True).strip()
    env['LEAN_PATH'] = os.pathsep.join((str(build), search))
    lean = ['lean', '-j1', '--memory=7600', '-DwarningAsError=true', f'--root={build}']
    version = subprocess.check_output(['lean', '--version'], cwd=FC, env=env, text=True).strip()
    if not version.startswith('Lean (version 4.33.1,'):
        raise ValueError('Unexpected Lean version: ' + version)

    # The checker stages the parent when it checks the reduction. The new
    # reduction also needs a module artifact for the two exact type audits.
    prerequisite = build / Path(*REGISTRY_MODULE.split('.')).with_suffix('.lean')
    prerequisite.parent.mkdir(exist_ok=True)
    installed = FC / '.lake/build/lib/lean/OMAReductions'
    for path in installed.glob('*.olean'):
        dest = prerequisite.parent / path.name
        if path.stem != prerequisite.stem and not dest.exists():
            os.link(path, dest)
    shutil.copyfile(HERE / 'registry' / (REDUCTION + '.lean'), prerequisite)
    subprocess.run([*lean, '-DautoImplicit=false', '-DrelaxedAutoImplicit=false', '-o',
                    str(prerequisite.with_suffix('.olean')), str(prerequisite)], cwd=FC, env=env, check=True)
    path = package / (NORMALIZE + '.lean')
    subprocess.run([*lean, '-o', str(path.with_suffix('.olean')), str(path)], cwd=FC, env=env, check=True)
    audit_entry(lean, env, output, entry, imports, suffix)

    inspector = (HERE / 'OriginalDependencies.lean').read_text(encoding='utf8')
    start = inspector.index('  let mut requests := ')
    end = inspector.index('  for (roots,', start)
    selected = ', '.join('``' + root for root in roots)
    inspector = inspector[:start] + f'  let requests := [([{selected}], "{step}", false, fullDir)]\n' + inspector[end:]
    scan = output / ('Dependencies' + suffix + '.lean')
    scan.write_text(inspector.replace('import MDO4.FourDimensional\n', imports), encoding='utf8', newline='\n')
    subprocess.run([*lean, str(scan)], cwd=FC, env=env, check=True)

    root_module = NORMALIZE
    if full:
        root_module = 'CanonicalContactBudgetImports'
        (package / (root_module + '.lean')).write_text(imports, encoding='utf8', newline='\n')
    else:
        ordinary = output / 'no-ordinary-dispatch'
        ordinary.mkdir(exist_ok=True)
        for name in ('old', 'early'):
            (ordinary / (name + '.tsv')).write_bytes(b'')
    _, sources = selected_modules(build, output / (step + '.tsv'), ordinary, False,
                                  include_solution=False, root_module=root_module)
    if full:
        from standalone.tables import pack, principal_modules, section_tree_data
        pack(sources, principal_modules(), section_tree_data())
    header = f'import {REGISTRY_MODULE}\nimport Mathlib\n\n/-! The canonical seven-contact proof. -/\n\n'
    source = standard(header + ''.join(sources.values()) + '\n' + entry)
    if full:
        from CompactChartRemainderTables import transformed
        from GaleStandaloneSections import replace_section_tree
        source = transformed(replace_section_tree(source))
    data = source.encode('utf8')
    if b'import MDO4.' in data or (not full and len(data) > 524_288):
        raise ValueError('Unexpected single-file size or import')
    file = output / (REDUCTION + '.' + suffix + '.lean')
    file.write_bytes(data)
    print(file, len(data), 'bytes', sha256(data).hexdigest(), flush=True)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--build', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--step', choices=('normalize', 'budget'), default='normalize')
    parser.add_argument('--ordinary', type=Path, help='ordinary sign inventory from the same checked build')
    options = parser.parse_args()
    if options.step == 'budget' and options.ordinary is None:
        parser.error('the budget child requires --ordinary')
    render(options.build.resolve(), options.output.resolve(), options.step,
           options.ordinary.resolve() if options.ordinary else None)
