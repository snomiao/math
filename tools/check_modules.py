"""Ensure that the axiom audit included every project source module."""
from pathlib import Path

expected = {"Spectral"} | {
    ".".join(p.with_suffix("").parts)
    for p in Path("Spectral").rglob("*.lean")
}
lines = Path("build/modules.txt").read_text().splitlines()
seen = {
    line.removeprefix("Checked module ")
    for line in lines if line.startswith("Checked module ")
}
if seen != expected:
    raise SystemExit(f"Unexpected module set. Missing {expected-seen}, extra {seen-expected}")
if "Transitive axiom set [propext, Classical.choice, Quot.sound]" not in lines:
    raise SystemExit("Unexpected transitive axiom report")
print(f"All {len(expected)} project modules included.")
