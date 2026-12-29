"""Fail on omitted declarations and on any nonstandard Lean axiom."""
from pathlib import Path
import re

audit = Path("Audit.lean").read_text()
expected = set(re.findall(r"^#print axioms (\S+)", audit, re.M))
observed = set()
allowed = {"propext", "Classical.choice", "Quot.sound"}
for line in Path("build/axioms.txt").read_text().splitlines():
    report = re.fullmatch(r"'(\S+)' depends on axioms: \[(.*)\]", line)
    if report is None:
        raise SystemExit(f"Unexpected audit output {line!r}")
    decl, axioms = report.groups()
    extra = set(axioms.split(", ")) - allowed
    if extra:
        raise SystemExit(f"{decl} uses {extra}")
    observed.add(decl)
if not expected or expected != observed:
    raise SystemExit("Incomplete axiom report")
print(f"Checked {len(observed)} declarations.")
