PYTHON ?= .venv/bin/python
TECTONIC ?= tectonic
TEXFLAGS ?=

.PHONY: check proof audit numerical paper source
check: audit numerical paper source

proof:
	lake build

audit: proof
	mkdir -p build
	lake env lean Audit.lean > build/axioms.txt
	cat build/axioms.txt
	$(PYTHON) tools/check_audit.py

numerical:
	$(PYTHON) numerics/check.py
	$(PYTHON) numerics/coupled.py
	$(PYTHON) numerics/radial.py
	$(PYTHON) numerics/ratio.py

paper:
	mkdir -p build
	$(TECTONIC) $(TEXFLAGS) --keep-logs --outdir build paper/main.tex
	! grep -E 'Undefined|undefined references|Overfull|Missing character|^!' build/main.log

source:
	mkdir -p build
	$(PYTHON) tools/pack.py
