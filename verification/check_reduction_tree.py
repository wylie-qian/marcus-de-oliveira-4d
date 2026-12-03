"""Verify the archived file hashes and report local closure at a registry step."""

from argparse import ArgumentParser
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[1]
LIMIT = 512 * 1024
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
        by_target.setdefault(target, []).append(Submission(identifier, len(data), children))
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


def report(target):
    files, missing = solve(target, load_submissions())
    proofs = [x for x in files if not x.children]
    return dict(target=target, locally_closed=not missing, accepted_proofs=len(proofs),
                accepted_reductions=len(files) - len(proofs), proof_bytes=sum(x.size for x in proofs),
                all_files_bytes=sum(x.size for x in files), largest_file_bytes=max((x.size for x in files), default=0),
                pending_steps=missing)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('target', nargs='?', default=ORIGINAL,
                        help=f'registry step ID or "four" for {FOUR_DIMENSIONAL}')
    args = parser.parse_args()
    print(json.dumps(report(FOUR_DIMENSIONAL if args.target == 'four' else args.target), indent=2))
