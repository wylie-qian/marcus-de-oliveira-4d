"""Render the independent children of the proposed seven-contact reduction."""
from argparse import ArgumentParser
from hashlib import sha256
import os
from pathlib import Path
import subprocess

from OriginalEntries import source_for
from standalone.proof_syntax import standard
from standalone.source import selected_modules
from verify import FC, HERE, check_pins, dependency_order

REDUCTION = 'DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H1.R1.H2.R1'
NAMESPACE = 'OMA.R_' + REDUCTION.replace('.', '_')
STEPS = {'growth': ('SevenContactGrowthStep','reach','H1','U p w h c f hm hp','U p c f hm hp'),
         'finite': ('SevenContactFiniteStep','bound','H2','U p c f w h hm hc','U p c f hm hc')}


def render(checked, output, step, ordinary):
    check_pins()
    module, proof, child, arguments, application = STEPS[step]
    root = 'OMA.MDO4.'+module+'.'+proof
    build = output/'build'
    package = build/'MDO4'
    package.mkdir(parents=True, exist_ok=True)
    for name in dependency_order((module,)):
        dst = package/(name+'.lean')
        source = source_for(name)
        if name == module:
            dst.write_text(source, encoding='utf8', newline='\n')
            continue
        old = checked/'MDO4'/dst.name
        if old.read_text(encoding='utf8') != source:
            raise ValueError('Source mismatch in '+name)
        for ext in ('.lean','.olean'):
            path = dst.with_suffix(ext)
            if not path.exists():
                os.link(old.with_suffix(ext), path)
    env = {**os.environ, 'LEAN_PATH': str(build), 'MDO4_INVENTORY_DIR': str(output)}
    lean = ['lake','env','lean','-j1','--memory=7600','-DwarningAsError=true',f'--root={build}']
    subprocess.run([*lean,'-o',str(package/(module+'.olean')),str(package/(module+'.lean'))],cwd=FC,env=env,check=True)
    inspector = (HERE/'OriginalDependencies.lean').read_text(encoding='utf8')
    begin = inspector.index('  let mut requests :=')
    end = inspector.index('  for (roots,', begin)
    inspector = inspector[:begin]+f'  let requests := [([``{root}],"{step}",false,fullDir)]\n'+inspector[end:]
    audit = output/'SectionDependencies.lean'
    audit.write_text(inspector.replace('import MDO4.FourDimensional','import MDO4.'+module)+
                     '\n#print axioms '+root+'\n',encoding='utf8',newline='\n')
    subprocess.run([*lean, str(audit)],cwd=FC,env=env,check=True)
    if step == 'growth':
        ordinary = output/'no-ordinary-dispatch'
        ordinary.mkdir(exist_ok=True)
        for name in ('old','early'):
            (ordinary/(name+'.tsv')).write_bytes(b'')
    _, modules = selected_modules(build, output/(step+'.tsv'), ordinary, False,
                                  include_solution=False, root_module=module)
    if step == 'finite':
        from standalone.tables import pack, principal_modules, section_tree_data
        pack(modules, principal_modules(), section_tree_data())
    mod = 'OMAReductions.'+NAMESPACE.removeprefix('OMA.')
    src = 'import '+mod+'\nimport Mathlib\n\n'+''.join(modules.values())
    entry = (f'theorem OMA.solution : {NAMESPACE}.{child} := by\n'
             f'  intro {arguments}\n'
             f'  exact {root} {application}\n')
    src = standard(src+'\n'+entry)
    if step == 'finite':
        from GaleStandaloneSections import replace_section_tree
        from CompactChartRemainderTables import transformed
        src = transformed(replace_section_tree(src))
    data = src.encode('utf8')
    if (step=='growth' and len(data)>524288) or b'import MDO4.' in data:
        raise ValueError('Unexpected single-file size or import')
    (output/(REDUCTION+'.'+child+'.lean')).write_bytes(data)
    (output/'CheckEntry.lean').write_text(f'import {mod}\nimport MDO4.{module}\n\n'+
        '/-! Check the proposed child at its registry type in the isolated local snapshot. -/\n\n'+entry+
        f'\nexample : _root_.{NAMESPACE}.{child} := _root_.OMA.solution\n#print axioms OMA.solution\n',
        encoding='utf8',newline='\n')
    print('Standalone seven-contact '+step,len(data),'bytes',sha256(data).hexdigest(),flush=True)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--build', required=True, type=Path)
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('--step', choices=STEPS, default='growth')
    parser.add_argument('--ordinary', type=Path, help='ordinary sign inventory from the same checked build')
    options = parser.parse_args()
    if options.step=='finite' and options.ordinary is None:
        parser.error('the finite child requires --ordinary')
    render(options.build.resolve(), options.output.resolve(), options.step,
           options.ordinary.resolve() if options.ordinary else None)
