#!/usr/bin/env python3
"""Reject proof placeholders in project Lean code, ignoring nested comments and strings."""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]

def code_only(source):
    out = []
    i, nesting, string = 0, 0, False
    while i < len(source):
        two = source[i:i+2]
        if nesting:
            if two == '/-':
                nesting += 1
                i += 2
            elif two == '-/':
                nesting -= 1
                i += 2
            else:
                i += 1
            out.append(' ')
        elif string:
            if source[i] == '\\':
                i += 2
            elif source[i] == '"':
                string = False
                i += 1
            else:
                i += 1
            out.append(' ')
        elif two == '/-':
            nesting = 1
            i += 2
            out.append(' ')
        elif two == '--':
            end = source.find('\n', i)
            i = len(source) if end == -1 else end
            out.append(' ')
        elif source[i] == '"':
            string = True
            i += 1
            out.append(' ')
        else:
            out.append(source[i])
            i += 1
    if nesting or string:
        raise ValueError('Unterminated comment or string')
    return ''.join(out)

paths = sorted((ROOT / 'BourgadeHuang').rglob('*.lean'))
paths += [ROOT / 'BourgadeHuang.lean', ROOT / 'Audit.lean']
bad, total = [], 0
modules = {}
for path in paths:
    code = code_only(path.read_text())
    if path.name != 'Audit.lean':
        modules['.'.join(path.relative_to(ROOT).with_suffix('').parts)] = code
    total += len(re.findall(r'\btheorem\b', code))
    forbidden = re.findall(r'\b(?:sorry|sorryAx|admit|axiom|native_decide)\b', code)
    if forbidden:
        bad.append((str(path.relative_to(ROOT)), forbidden))
if bad:
    print(bad)
    sys.exit(1)
reachable, pending = set(), ['BourgadeHuang']
while pending:
    name = pending.pop()
    if name in reachable:
        continue
    reachable.add(name)
    pending.extend(dep for dep in re.findall(r'^import\s+(BourgadeHuang[\w.]*)',
                   modules[name], re.MULTILINE) if dep in modules)
unreachable = sorted(set(modules) - reachable)
if unreachable:
    print('FAIL: project modules not imported by the root build:', unreachable)
    sys.exit(1)
print(f'PASS: {len(paths)} Lean source files; {total} theorem declarations; '
      'no proof placeholders, custom axiom declarations, or native_decide.')
print(f'PASS: all {len(modules)} project modules are reachable from the root import.')
print('This source audit complements kernel checking and theorem-hypothesis review.')
