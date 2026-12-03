"""Verify the archived file hashes and report local closure at a registry step."""

from argparse import ArgumentParser
from dataclasses import dataclass
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess


ROOT = Path(__file__).resolve().parents[1]
LIMIT = 512 * 1024
CHECKER = '5e4a62190f817d5a05693e94978d8e48d6aeda7c'
ORIGINAL = 'DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H1.R1.H2'
FOUR_DIMENSIONAL = ORIGINAL.removesuffix('.R1.H2')


def namespace(identifier):
    return 'OMA.R_' + re.sub('[^A-Za-z0-9]', '_', identifier)


def step_type(identifier):
    parent, step = identifier.rsplit('.', 1)
    if not re.fullmatch(r'H[1-4]', step):
        raise ValueError(f'Unexpected step identifier {identifier}')
    return namespace(parent) + '.' + step


@dataclass(frozen=True)
class Submission:
    identifier: str
    size: int
    archived: str
    submitted: str
    sha256: str
    theorem: str
    lean_type: str
    children: tuple[str, ...] = ()


def load_submissions():
    verification = ROOT / 'verification'
    canonical = json.loads((verification / 'canonical-contact-registry.json').read_bytes())
    first = json.loads((verification / 'seven-contact-registry.json').read_bytes())
    upstream = json.loads((verification / 'four-dimensional-upstream/registry.json').read_bytes())
    entries = [(r['archived'], r['file'], r, r) for manifest in (canonical, upstream)
               for r in manifest['files'].values()]
    for r in first['files'].values():
        entries.append((r['file'], r['verdict']['file'], r, r['verdict']))

    by_target = {}
    for archived, submitted, report, verdict in entries:
        data = (ROOT / archived).read_bytes()
        if len(data) != report['bytes'] or sha256(data).hexdigest() != report['sha256']:
            raise ValueError(f'Archive hash or length mismatch at {archived}')
        if verdict['verdict'] != 'accepted':
            continue
        identifier = Path(submitted).stem
        if len(data) > LIMIT:
            raise ValueError(f'Accepted file exceeds the recorded default limit at {archived}')
        folder = Path(submitted).parts[0]
        if folder == 'proofs':
            target = identifier
            theorem = 'OMA.solution'
            children = ()
        elif folder == 'reductions':
            target, suffix = identifier.rsplit('.', 1)
            if not re.fullmatch(r'R[1-3]', suffix):
                raise ValueError(f'Unexpected reduction name at {archived}')
            theorem = namespace(identifier) + '.main'
            names = re.findall(r'^def (H[1-4])\s*:\s*Prop\s*:=', data.decode('utf8'), re.M)
            if not 2 <= len(names) <= 4 or names != [f'H{k+1}' for k in range(len(names))]:
                raise ValueError(f'Unexpected hypothesis declarations at {archived}')
            children = tuple(identifier + '.' + name for name in names)
        else:
            raise ValueError(f'Unexpected registry directory at {submitted}')
        if verdict['theorem'] != theorem or verdict['target'] != step_type(target):
            raise ValueError(f'The recorded theorem or target differs at {archived}')
        by_target.setdefault(target, []).append(Submission(
            identifier, len(data), archived, submitted, report['sha256'], theorem, step_type(target), children))
    return by_target


def solve(target, by_target):
    choices = []
    for entry in by_target.get(target, ()):
        files = [entry]
        missing = []
        for child in entry.children:
            checked, open_steps = solve(child, by_target)
            files.extend(checked)
            missing.extend(open_steps)
        choices.append((files, missing))
    if not choices:
        return [], [target]
    return min(choices, key=lambda choice: (len(choice[1]), sum(x.size for x in choice[0])))


def totals(target, files, missing):
    proofs = [x for x in files if not x.children]
    return dict(target=target, locally_closed=not missing, accepted_proofs=len(proofs),
                accepted_reductions=len(files) - len(proofs), proof_bytes=sum(x.size for x in proofs),
                all_files_bytes=sum(x.size for x in files), largest_file_bytes=max((x.size for x in files), default=0),
                pending_steps=missing)


def report(target):
    return totals(target, *solve(target, load_submissions()))


def place_source(checkout, entry):
    source = (ROOT / entry.archived).read_bytes()
    dest = checkout / entry.submitted
    if dest.exists() and dest.read_bytes() != source:
        raise ValueError(f'Conflicting local source at {dest}')
    if not dest.exists():
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(source)


def replay(checkout, files, submissions):
    checkout = checkout.resolve()
    revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=checkout, text=True).strip()
    if revision != CHECKER:
        raise ValueError(f'Expected checker revision {CHECKER}, found {revision}')
    env = os.environ.copy()
    # The prospective reductions are local source files in this checkout.
    env.pop('OMA_CHECK_GIT_SOURCE', None)
    receipts = checkout / '.oma' / 'four-dimensional-replay'
    receipts.mkdir(parents=True, exist_ok=True)
    reductions = {entry.identifier: entry for choices in submissions.values() for entry in choices if entry.children}
    root = files[0]
    target = root.identifier.rsplit('.', 1)[0] if root.children else root.identifier
    parent = target.rsplit('.', 1)[0]
    ancestors = []
    while parent in reductions:
        ancestors.append(reductions[parent])
        parent = parent.rsplit('.', 2)[0]
    for ancestor in reversed(ancestors):
        place_source(checkout, ancestor)
    for entry in files:
        place_source(checkout, entry)
        receipt = receipts / (entry.identifier + '.json')
        print(f'Checking {entry.submitted}', flush=True)
        subprocess.run(['bash', 'tools/check.sh', entry.submitted, receipt.relative_to(checkout).as_posix()],
                       cwd=checkout, env=env, check=True)
        result = json.loads(receipt.read_bytes())
        if (result.get('verdict'), result.get('theorem'), result.get('target')) != (
                'accepted', entry.theorem, entry.lean_type):
            raise ValueError(f'Unexpected verdict in {receipt}')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('target', nargs='?', default=ORIGINAL,
                        help=f'registry step ID or "four" for {FOUR_DIMENSIONAL}')
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--files', action='store_true', help='include the exact source paths and hashes in replay order')
    mode.add_argument('--replay', type=Path, metavar='CHECKOUT',
                      help='run the original checker for the full tree in a prepared verifier checkout')
    args = parser.parse_args()
    target = FOUR_DIMENSIONAL if args.target == 'four' else args.target
    submissions = load_submissions()
    files, missing = solve(target, submissions)
    summary = totals(target, files, missing)
    if args.files:
        summary['files'] = [dict(archived=x.archived, file=x.submitted, bytes=x.size, sha256=x.sha256) for x in files]
    if args.replay:
        if missing:
            parser.error('the requested subtree still has open steps')
        replay(args.replay, files, submissions)
    print(json.dumps(summary, indent=2))
