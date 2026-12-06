"""Restore the frozen paper commit or replay its acceptance checks with Git and Lean."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess


HERE = Path(__file__).resolve().parent
RECEIPT = json.loads((HERE / 'receipt.json').read_text(encoding='utf-8'))
PAPER = 'arxiv/' + RECEIPT['paper']
UPSTREAM = 'https://github.com/google-deepmind/formal-papers-2026.git'


def git(repo, *args):
    return subprocess.check_output(['git', *args], cwd=repo, text=True).strip()


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def verify_repo(repo):
    tip = RECEIPT['package_commit']
    require(git(repo, 'rev-parse', 'HEAD') == tip, 'Wrong package commit')
    require(git(repo, 'show', '-s', '--format=%P', tip) == RECEIPT['base_commit'], 'Unexpected parent')
    require(git(repo, 'rev-parse', f'HEAD:{PAPER}') == RECEIPT['package_tree'], 'Wrong paper tree')
    paths = git(repo, 'diff', '--name-status', '--no-renames', 'HEAD^', 'HEAD').splitlines()
    require(len(paths) == RECEIPT['files'] and all(p.startswith(f'A\t{PAPER}/') for p in paths),
            'The commit must add only the single paper directory')
    require(not git(repo, 'status', '--porcelain'), 'The checkout contains local changes')


def restore(dest, source):
    bundle = HERE / 'paper.bundle'
    require(hashlib.sha256(bundle.read_bytes()).hexdigest() == RECEIPT['bundle_sha256'], 'Wrong bundle SHA-256')
    require(not dest.exists(), 'Choose a destination that does not exist')
    git(None, 'clone', '--no-checkout', '--filter=blob:none', '--single-branch', '--branch', 'main',
        '--origin', 'upstream', source, str(dest))
    git(dest, 'sparse-checkout', 'set', '--cone', PAPER)
    git(dest, 'bundle', 'verify', str(bundle))
    git(dest, 'fetch', '--no-tags', str(bundle), RECEIPT['bundle_ref'])
    require(git(dest, 'rev-parse', 'FETCH_HEAD') == RECEIPT['package_commit'], 'Wrong bundle ref')
    git(dest, 'switch', '--detach', 'FETCH_HEAD')
    verify_repo(dest)
    print(RECEIPT['package_commit'], dest / PAPER)


def check(repo):
    verify_repo(repo)
    for item in RECEIPT['checks']:
        print(item['check'], *item['argv'], flush=True)
        subprocess.run(item['argv'], check=True, cwd=repo / PAPER)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='action', required=True)
    recovery = sub.add_parser('restore')
    recovery.add_argument('destination', type=Path)
    recovery.add_argument('--base-repo', default=UPSTREAM, help='official URL or a local clone of its main branch')
    replay = sub.add_parser('check')
    replay.add_argument('destination', type=Path)
    args = parser.parse_args()
    if args.action == 'restore':
        restore(args.destination.resolve(), args.base_repo)
    else:
        check(args.destination.resolve())
