PYTHON ?= .venv/bin/python
TECTONIC ?= tectonic
TEXFLAGS ?=

.PHONY: check proof audit audit-all numerical floor-check paper edges robin source
check: audit audit-all numerical paper edges robin source

proof:
	lake build

audit: proof
	mkdir -p build
	lake env lean Audit.lean > build/axioms.txt
	cat build/axioms.txt
	$(PYTHON) tools/check_audit.py

audit-all: proof
	mkdir -p build
	lake env lean AuditAll.lean > build/modules.txt
	tail -2 build/modules.txt
	$(PYTHON) tools/check_modules.py

build/floor: numerics/floor.cpp
	mkdir -p build
	$(CXX) -std=c++17 -O3 -Wall -Wextra $< -o $@

floor-check: build/floor
	build/floor

numerical: floor-check
	$(PYTHON) numerics/check.py
	$(PYTHON) numerics/coupled.py
	$(PYTHON) numerics/radial.py
	$(PYTHON) numerics/ratio.py
	$(PYTHON) numerics/barriers.py
	$(PYTHON) numerics/means.py
	$(PYTHON) numerics/angles.py
	$(PYTHON) numerics/partition.py
	$(PYTHON) numerics/forward.py
	$(PYTHON) numerics/cross.py
	$(PYTHON) numerics/opposite.py
	$(PYTHON) numerics/opposite_cert.py
	$(PYTHON) numerics/edge_front.py
	$(PYTHON) numerics/edge_front_cert.py
	$(PYTHON) numerics/edge_limits.py
	$(PYTHON) numerics/edge_budget_cert.py
	$(PYTHON) numerics/edge_entropy_cert.py
	$(PYTHON) numerics/edge_layer.py
	$(PYTHON) numerics/edge_layer_cert.py
	$(PYTHON) numerics/curvature.py
	$(PYTHON) numerics/attractive.py
	$(PYTHON) numerics/floor.py
	$(PYTHON) numerics/contrast.py
	$(PYTHON) numerics/near.py
	$(PYTHON) numerics/robin_sites.py
	$(PYTHON) numerics/robin_signed.py
	$(PYTHON) numerics/robin_pair.py
	$(PYTHON) numerics/robin_pair_cert.py
	$(PYTHON) numerics/robin_switch.py
	$(PYTHON) numerics/robin_chain.py
	$(PYTHON) numerics/robin_chain_cert.py
	$(PYTHON) numerics/robin_corner.py
	$(PYTHON) numerics/robin_layer_cert.py
	$(PYTHON) numerics/robin_layer.py
	$(PYTHON) numerics/robin_passage.py
	$(PYTHON) numerics/robin_edge_cert.py
	$(PYTHON) numerics/robin_edge.py
	$(PYTHON) numerics/robin_release_cert.py
	$(PYTHON) numerics/robin_width.py
	$(PYTHON) numerics/grid_motion_cert.py
	$(PYTHON) numerics/grid_motion.py
	$(PYTHON) numerics/long_mean.py
	$(PYTHON) numerics/long_profile_cert.py
	$(PYTHON) numerics/long_profile.py
	$(PYTHON) numerics/peaks.py
	$(PYTHON) numerics/cells.py
	$(PYTHON) numerics/half.py
	$(PYTHON) numerics/twisted.py
	$(PYTHON) numerics/angular.py
	$(PYTHON) numerics/switches.py
	$(PYTHON) numerics/angular_limits.py
	$(PYTHON) numerics/upper_entry.py
	$(PYTHON) numerics/upper_gain.py
	$(PYTHON) numerics/caps.py
	$(PYTHON) numerics/cap_phase.py
	$(PYTHON) numerics/cap_ratio.py
	$(PYTHON) numerics/cap_series.py
	$(PYTHON) numerics/cap_branch.py
	$(PYTHON) numerics/full_mean.py
	$(PYTHON) numerics/upper.py
	$(PYTHON) numerics/double_upper.py
	$(PYTHON) numerics/harmonics.py
	$(PYTHON) numerics/sixth.py
	$(PYTHON) numerics/modes.py
	$(PYTHON) numerics/reflection.py
	$(PYTHON) numerics/phase_width.py
	$(PYTHON) numerics/resonance.py
	$(PYTHON) numerics/high_max.py
	$(PYTHON) numerics/pole.py
	$(PYTHON) numerics/small.py
	$(PYTHON) numerics/cone.py
	$(PYTHON) numerics/threshold_cost.py
	$(PYTHON) numerics/paired.py
	$(PYTHON) numerics/rates.py
	$(PYTHON) numerics/certificate.py

paper:
	mkdir -p build
	$(TECTONIC) $(TEXFLAGS) --keep-logs --outdir build paper/main.tex
	! grep -E 'Undefined|undefined references|Overfull|Missing character|^!' build/main.log

edges:
	mkdir -p build
	$(PYTHON) tools/pack.py --edges
	$(TECTONIC) $(TEXFLAGS) --keep-logs --outdir build build/edges.tex
	! grep -E 'Undefined|undefined references|Overfull|Missing character|^!' build/edges.log

robin:
	mkdir -p build
	$(PYTHON) tools/pack.py --robin
	$(TECTONIC) $(TEXFLAGS) --keep-logs --outdir build build/robin.tex
	! grep -E 'Undefined|undefined references|Overfull|Missing character|^!' build/robin.log

source:
	mkdir -p build
	$(PYTHON) tools/pack.py
