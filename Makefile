CXX ?= g++
CXXFLAGS_AVX2 ?= -O3 -march=native -pthread
CXXFLAGS_SCALAR ?= -O3 -mno-avx2 -mno-fma -pthread

BIN_DIR := bin
CPP_SRCS := \
	$(BIN_DIR)/ordinary_50k \
	$(BIN_DIR)/supersing_all \
	$(BIN_DIR)/ps_16231 \
	$(BIN_DIR)/ps_general \
	$(BIN_DIR)/harvey_e2_and_anomalous \
	$(BIN_DIR)/hunt_sibling \
	$(BIN_DIR)/atlas_supersing_ord \
	$(BIN_DIR)/multirank_reg_scan \
	$(BIN_DIR)/ps_rank3 \
	$(BIN_DIR)/birch_mtt_general \
	$(BIN_DIR)/birch_mtt_fft

UNAME_M := $(shell uname -m)
ifeq ($(UNAME_M),x86_64)
CPP_SCALAR := $(BIN_DIR)/ordinary_50k_scalar $(BIN_DIR)/supersing_all_scalar
else
CPP_SCALAR :=
endif

.PHONY: all cpp hygiene lean papers verify-lean verify-fast test verify-full manifest clean

all: cpp

cpp: $(CPP_SRCS) $(CPP_SCALAR)

$(BIN_DIR):
	@mkdir -p $(BIN_DIR)

$(BIN_DIR)/ordinary_50k: src/cpp/ordinary_50k.cpp | $(BIN_DIR)
	$(CXX) $(CXXFLAGS_AVX2) $< -o $@

$(BIN_DIR)/supersing_all: src/cpp/supersing_all.cpp | $(BIN_DIR)
	$(CXX) $(CXXFLAGS_AVX2) $< -o $@

$(BIN_DIR)/ordinary_50k_scalar: src/cpp/ordinary_50k.cpp | $(BIN_DIR)
	$(CXX) $(CXXFLAGS_SCALAR) $< -o $@

$(BIN_DIR)/supersing_all_scalar: src/cpp/supersing_all.cpp | $(BIN_DIR)
	$(CXX) $(CXXFLAGS_SCALAR) $< -o $@

$(BIN_DIR)/ps_16231: src/cpp/ps_16231.cpp | $(BIN_DIR)
	$(CXX) $(CXXFLAGS_AVX2) $< -o $@

$(BIN_DIR)/ps_general: src/cpp/ps_general.cpp | $(BIN_DIR)
	$(CXX) $(CXXFLAGS_AVX2) $< -o $@

$(BIN_DIR)/harvey_e2_and_anomalous: src/cpp/harvey_e2_and_anomalous.cpp | $(BIN_DIR)
	$(CXX) $(CXXFLAGS_AVX2) $< -o $@

$(BIN_DIR)/hunt_sibling: src/cpp/hunt_sibling.cpp | $(BIN_DIR)
	$(CXX) $(CXXFLAGS_AVX2) $< -o $@

$(BIN_DIR)/atlas_supersing_ord: src/cpp/atlas_supersing_ord.cpp | $(BIN_DIR)
	$(CXX) $(CXXFLAGS_AVX2) $< -o $@

$(BIN_DIR)/multirank_reg_scan: src/cpp/multirank_reg_scan.cpp | $(BIN_DIR)
	$(CXX) $(CXXFLAGS_AVX2) $< -o $@

$(BIN_DIR)/ps_rank3: src/cpp/ps_rank3.cpp | $(BIN_DIR)
	$(CXX) $(CXXFLAGS_AVX2) $< -o $@

$(BIN_DIR)/birch_mtt_general: src/cpp/birch_mtt_general.cpp | $(BIN_DIR)
	$(CXX) $(CXXFLAGS_AVX2) -std=c++17 $< -o $@

$(BIN_DIR)/birch_mtt_fft: src/cpp/birch_mtt_fft.cpp | $(BIN_DIR)
	$(CXX) $(CXXFLAGS_AVX2) -std=c++17 $< -o $@

hygiene:
	@python3 scripts/audit_static_hygiene.py
	@python3 scripts/audit_static_hygiene.py --selftest
	@python3 scripts/audit_axioms.py --selftest

lean: hygiene
	export PATH="$$HOME/.elan/bin:$$PATH" && lake -d lean_formalization build BSDRank2 BSD2 BSDCert.Audit Audit OpenConjecture bsdrank2

papers:
	cd paper && for doc in bsd_higher_rank_pinch math_comp_noncm_bsd cpp_lean4_bsd_kernel; do \
		pdflatex -interaction=nonstopmode -halt-on-error $$doc.tex >/dev/null && \
		(grep -Fq '\bibliography{' $$doc.tex && bibtex $$doc >/dev/null || true) && \
		pdflatex -interaction=nonstopmode -halt-on-error $$doc.tex >/dev/null && \
		pdflatex -interaction=nonstopmode -halt-on-error $$doc.tex >/dev/null; \
	done

verify-lean:
	@SKIP_LATEX=1 bash scripts/verify_fast.sh

verify-fast:
	@bash scripts/verify_fast.sh

test: verify-fast

verify-full:
	@bash scripts/verify_full.sh

manifest:
	@python3 -c 'import hashlib, pathlib; root = pathlib.Path("."); skip_dirs = (".git/", "bin/", "lean_formalization/.lake/", "results/logs/"); skip_sfx = {".aux", ".bbl", ".blg", ".log", ".out", ".toc", ".pdf", ".bin", ".o", ".pyc"}; files = [p for p in sorted(root.rglob("*")) if p.is_file() and not p.as_posix().startswith(skip_dirs) and p.name != "MANIFEST.sha256" and p.suffix not in skip_sfx]; pathlib.Path("MANIFEST.sha256").write_text("\n".join(f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.as_posix()}" for p in files) + "\n"); print(f"Wrote MANIFEST.sha256 ({len(files)} files)")'

clean:
	rm -rf $(BIN_DIR)
	rm -f paper/*.aux paper/*.bbl paper/*.blg paper/*.log paper/*.out paper/*.toc
