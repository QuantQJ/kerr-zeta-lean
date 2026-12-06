#!/usr/bin/env python3
"""Generate AxiomAudit.lean: import every root module and #print axioms for every theorem/lemma."""
import re, pathlib
root = pathlib.Path(__file__).resolve().parent.parent
lake = (root / "lakefile.lean").read_text()
mods = re.findall(r"`([\w.]+)", lake.split("roots")[1].split("]")[0])
mods = [m for m in mods if m != "AxiomAudit"]
lines = [f"import {m}" for m in mods] + [""]
for m in mods:
    p = root / (m.replace(".", "/") + ".lean")
    src = p.read_text()
    src_nc = re.sub(r"/-.*?-/", "", src, flags=re.S)
    src_nc = re.sub(r"--.*", "", src_nc)
    ns = []
    for line in src_nc.splitlines():
        s = line.strip()
        mo = re.match(r"namespace\s+(\S+)", s)
        if mo: ns.append(mo.group(1)); continue
        mo = re.match(r"end\s+(\S+)", s)
        if mo and ns and ns[-1] == mo.group(1): ns.pop(); continue
        mo = re.match(r"(?:@\[[^\]]*\]\s*)?(?:protected\s+|noncomputable\s+)*(?:theorem|lemma)\s+([^\s:({\[]+)", s)
        if mo:
            name = mo.group(1)
            full = name if name.startswith("_root_.") else ".".join(ns + [name])
            lines.append(f"#print axioms {full.replace('_root_.', '')}")
(root / "AxiomAudit.lean").write_text("\n".join(lines) + "\n")
print(len(mods), "modules,", sum(l.startswith("#print") for l in lines), "theorems")
