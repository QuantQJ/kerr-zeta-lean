import re, sys
txt = open('audit.txt').read()
flat = re.sub(r"\s+", " ", txt)
names = [l.split(None, 2)[2].strip() for l in open('AxiomAudit.lean') if l.startswith('#print axioms')]
std = {"propext", "Classical.choice", "Quot.sound"}
fail = []
if 'sorryAx' in txt:
    fail.append('sorryAx appears in audit output')
for lst in re.findall(r"depends on axioms: \[([^\]]*)\]", flat):
    extra = set(a.strip() for a in lst.split(",")) - std
    if extra:
        fail.append(f'non-standard axioms {sorted(extra)}')
missing = []
for n in names:
    pat = re.escape("'" + n + "'") + r" (depends on axioms: \[[^\]]*\]|does not depend on any axioms)"
    if not re.search(pat, flat):
        missing.append(n)
if missing:
    fail.append(f'{len(missing)} audited names without a result, e.g. {missing[:5]}')
errs = re.findall(r"^\S+:\d+:\d+: error.*$", txt, re.M)
if errs:
    fail.append(f'{len(errs)} errors, e.g. {errs[0][:200]}')
print(f"names {len(names)}  missing {len(missing)}  failures {len(fail)}")
for f in fail: print('::error::' + f)
sys.exit(1 if fail else 0)
