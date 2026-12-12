#!/usr/bin/env bash
# Pass a prebuilt Mathlib checkout, or invoke from a matching lake env.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
if [[ $# -eq 1 ]]; then
  cd "$1"
  exec lake env bash "$here/verify.sh"
fi
cd "$here/../lean"
python3 - <<'PY'
import os, pathlib, re, subprocess, tempfile
def run(args, env=None):
    p = subprocess.run(args, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(p.stdout, end='', flush=True)
    p.check_returncode()
    return p.stdout
ver = run(['lean', '--version'])
if not any('version ' + v + ',' in ver for v in ('4.25.0', '4.33.1')):
    raise SystemExit('Expected Lean 4.25.0 (pinned) or 4.33.1 (compatibility check)')
allow = {'propext', 'Classical.choice', 'Quot.sound'}
with tempfile.TemporaryDirectory(prefix='sidestep-build-') as temp:
    env = dict(os.environ)
    env['LEAN_PATH'] = temp + os.pathsep + env.get('LEAN_PATH', '')
    for f,need in [('Join', ['robust_yes', 'robust_decode']),
                   ('Radius',['join_parameters','gap_parameters','radius_gap']),
                   ('Linear',['simple_join','linear_gap']),
                   ('Audit', ['changes_cover','simple_linear_gap','offset_dichotomy',
                              'classes_bound','path_leaves_obstruction'])]:
        src = pathlib.Path(f + '.lean')
        if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|partial)\b', src.read_text()):
            raise SystemExit(f'Forbidden placeholder or declaration in {src}')
        out = run(['lean','-o',os.path.join(temp,f+'.olean'),str(src)],env)
        for name in need:
            m = re.search(r"'SidestepLinear\." + name + r"' depends on axioms: \[([^\]]*)\]", out)
            if not m or not set(m[1].split(', ')) <= allow:
                raise SystemExit(f'Unexpected axiom report: {name}')
print('Lean checks: PASS')
PY
python3 "$here/verify.py"
python3 "$here/verify_upper.py"
