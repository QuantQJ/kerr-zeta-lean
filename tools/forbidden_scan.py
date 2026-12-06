#!/usr/bin/env python3
"""Scan .lean sources for forbidden constructs OUTSIDE comments/docstrings:
sorry, axiom declarations, native_decide, theorems concluding `True`, structures with a `False` field."""
import re, sys, pathlib

# Scope: the modules the build actually compiles -- every root in lakefile.lean plus the local modules they import,
# transitively. These are exactly the files the axiom audit covers.
# Files that are not built (scratch, calibration exercises such as audit-20261106/{ECC_fix,Singular_fix,refute}.lean,
# which carry deliberate `sorry`s and are not part of the RH development) are reported as notices, never as errors.
roots = re.findall(r"`([A-Za-z0-9_.]+)", re.search(r"roots\s*:=\s*#\[(.*?)\]", pathlib.Path('lakefile.lean').read_text(), re.S).group(1))
def local(mod):
    f = pathlib.Path(*mod.split('.')).with_suffix('.lean')
    return f if f.exists() else None
built, todo = set(), [m for m in roots]
while todo:
    f = local(todo.pop())
    if f is None or f in built: continue
    built.add(f)
    todo += re.findall(r"^import\s+([A-Za-z0-9_.]+)", f.read_text(encoding='utf-8'), re.M)

def scan(p):
    src = p.read_text(encoding='utf-8')
    hits = []
    code = re.sub(r"/-.*?-/", lambda m: "\n" * m.group(0).count("\n"), src, flags=re.S)  # block comments/docstrings, line count preserved
    code = re.sub(r"--[^\n]*", "", code)                  # line comments
    src_lines = src.splitlines()
    for i, line in enumerate(code.splitlines(), 1):
        if re.search(r"\bsorry\b", line): hits.append((p, i, 'sorry', line.strip()))
        if re.match(r"\s*axiom\s", line): hits.append((p, i, 'axiom', line.strip()))
        if 'native_decide' in line: hits.append((p, i, 'native_decide', line.strip()))
        if re.search(r":\s*True\s*:=", line): hits.append((p, i, 'True-conclusion', line.strip()))
        if re.search(r"^\s+\w+\s*:\s*False\s*$", line) and 'audit:allow-false-field' not in src_lines[i-1]:
            hits.append((p, i, 'False-field', line.strip()))
    return hits

bad = [h for p in sorted(built) for h in scan(p)]
others = [p for p in sorted(pathlib.Path('.').rglob('*.lean')) if '.lake' not in p.parts and p not in built]
noted = [(p, scan(p)) for p in others]
for p, i, k, l in bad: print(f"::error file={p},line={i}::{k}: {l[:120]}")
for p, h in noted:
    if h: print(f"::notice file={p}::not built ({len(h)} forbidden pattern(s); outside the audited development)")
print(f"scanned {len(built)} built modules; forbidden hits: {len(bad)}; {len(others)} unbuilt .lean files not gated")
sys.exit(1 if bad else 0)