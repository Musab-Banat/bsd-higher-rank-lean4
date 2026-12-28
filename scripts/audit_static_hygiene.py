#!/usr/bin/env python3
"""Wave 13 Pre-Build Static Hygiene & Zero-Orphan Gate for BSD Higher-Rank Lean 4.

Enforces (without requiring lean/lake):
1. Comment-stripped scan: 0 banned tokens (sorryAx, sorry, native_decide, _native.,
   ofReduceBool, trustCompiler) across all production Lean modules (excluding
   isolated Tier-4 OpenConjecture.lean and documented Tier-3 BSD2.lean / Main.lean).
2. Zero orphan .lean modules under lean_formalization/BSDCert/ and BSDRank2/
   (every file must be transitively or directly imported by another .lean file,
   except allowed standalone entrypoints BSDCert/Audit.lean).
3. RESEARCH_CLAIMS.csv structural integrity (exact 13 columns on every row).
"""
from __future__ import annotations

from collections import defaultdict
import csv
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean_formalization"
ALLOWED_ENTRYPOINTS = {"BSDCert.Audit"}
EXEMPT_FROM_BANNED = {
    "OpenConjecture.lean",  # Isolated Tier-4 open conjecture (intentional sorry)
    "BSD2.lean",            # Documented Tier-3 native_decide archive (isolated from BSDRank2)
    "Audit.lean",           # Audits Tier-3 BSD2 alongside BSDRank2
}
BANNED_PATTERNS = [
    r"\bsorryAx\b",
    r"\bsorry\b",
    r"\bnative_decide\b",
    r"_native\.",
    r"\bofReduceBool\b",
    r"\btrustCompiler\b",
]


def strip_lean_comments(text: str) -> str:
    out: list[str] = []
    i, n, depth = 0, len(text), 0
    while i < n:
        if depth == 0 and text[i : i + 2] == "--":
            while i < n and text[i] != "\n":
                i += 1
        elif text[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and text[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(text[i])
            i += 1
        else:
            i += 1
    if depth != 0:
        raise ValueError("Unbalanced /- -/ block comment")
    return "".join(out)


def main() -> int:
    errors: list[str] = []
    lean_files = sorted(LEAN_DIR.rglob("*.lean"))
    # Skip .lake build cache if present
    lean_files = [p for p in lean_files if ".lake" not in p.parts]

    imported_mods: set[str] = set()
    scanned = 0
    for p in lean_files:
        rel = p.relative_to(LEAN_DIR).as_posix()
        txt = p.read_text(encoding="utf-8")
        try:
            code = strip_lean_comments(txt)
        except ValueError as exc:
            errors.append(f"{rel}: {exc}")
            continue
        for m in re.finditer(r"^import\s+([A-Za-z0-9_.]+)", code, re.M):
            imported_mods.add(m.group(1))
        if rel not in EXEMPT_FROM_BANNED:
            scanned += 1
            for pat in BANNED_PATTERNS:
                if re.search(pat, code):
                    errors.append(f"{rel}: banned token matching /{pat}/")

    # Zero-orphan check under BSDCert/ and BSDRank2/
    orphans: list[str] = []
    for sub in ("BSDCert", "BSDRank2"):
        sub_dir = LEAN_DIR / sub
        if not sub_dir.is_dir():
            continue
        for p in sorted(sub_dir.glob("*.lean")):
            mod = f"{sub}.{p.stem}"
            if mod not in imported_mods and mod not in ALLOWED_ENTRYPOINTS:
                orphans.append(f"{sub}/{p.name}")
    if orphans:
        errors.append(f"Orphan .lean files not imported anywhere ({len(orphans)}): {orphans}")

    # 100% #print axioms check on all Universal & promoted AG1 modules
    strict_axiom_modules = [
        "BSDCert/VeluThreePullbackUniversal.lean",
        "BSDCert/GramSchurUniversal.lean",
        "BSDCert/AnomalousBlockScaleUniversal.lean",
        "BSDCert/AG1FormalGroupReduction.lean",
        "BSDCert/AG1FormalGroupFrobenius.lean",
        "BSDCert/AG1NagellLutzHeightBezout.lean",
        "BSDCert/AG1CanonicalHeightClosure.lean",
        "BSDRank2/AG1StrictSelmerHigherRank.lean",
        "BSDRank2/AG1FormalGroupTorsionFree.lean",
        "BSDRank2/AG1FormalLogIsometry.lean",
        "BSDRank2/AG1UniversalW3Law.lean",
        "BSDRank2/AG1UniversalMTTKCert.lean",
        "BSDRank2/AG1AnomalousE2KernelTheorem.lean",
        "BSDRank2/AG1AnomalousHKDepthTheorem.lean",
        "BSDRank2/AG1FormalAnomalousPoleProof.lean",
        "BSDRank2/OpenAIBSDCoreDistillation.lean",
    ]
    strict_checked = 0
    strict_thms = 0
    for rel in strict_axiom_modules:
        fp = LEAN_DIR / rel
        if not fp.is_file():
            continue
        strict_checked += 1
        code = strip_lean_comments(fp.read_text(encoding="utf-8"))
        pub = re.findall(r"^(?:theorem|lemma)\s+([A-Za-z0-9_']+)", code, re.M)
        prs = re.findall(r"^#print\s+axioms\s+([A-Za-z0-9_'.]+)", code, re.M)
        miss = [t for t in pub if t not in prs and not any(x.endswith("." + t) for x in prs)]
        strict_thms += len(pub)
        if miss:
            errors.append(f"{rel}: missing #print axioms for {miss}")

    # Lean 4 abbrev-unfold trap check: `abbrev foo := Mod.foo` must not be followed by bare `unfold foo`
    for p in lean_files:
        rel = p.relative_to(LEAN_DIR).as_posix()
        code = strip_lean_comments(p.read_text(encoding="utf-8"))
        for m in re.finditer(r"^abbrev\s+([A-Za-z0-9_']+)\s*:=\s*([A-Za-z0-9_.]+)", code, re.M):
            alias, target = m.group(1), m.group(2)
            if "." in target:
                for um in re.finditer(rf"\bunfold\s+{re.escape(alias)}\b([^\n]*)", code):
                    if target not in um.group(1):
                        errors.append(f"{rel}: bare `unfold {alias}` without `{target}` (Lean 4 abbrev trap)")

    # Wave 20 Lean 4.36.0 structural pre-CI gates: import-after-/-!, acyclic DAG, zero FQN collisions
    import_graph: dict[str, list[str]] = defaultdict(list)
    fqn_map: dict[str, set[str]] = defaultdict(set)
    for p in lean_files:
        rel = p.relative_to(LEAN_DIR).as_posix()
        mod = rel[:-5].replace("/", ".")
        txt = p.read_text(encoding="utf-8")
        doc_m = re.search(r"/-!", txt)
        imp_ms = list(re.finditer(r"^import\s+([A-Za-z0-9_.]+)", txt, re.M))
        if doc_m and imp_ms and imp_ms[-1].start() > doc_m.start():
            errors.append(f"{rel}: import statement appears after /-! module docstring")
        for m in imp_ms:
            import_graph[mod].append(m.group(1))
        if rel not in EXEMPT_FROM_BANNED:
            ns_stack: list[str] = []
            for line in strip_lean_comments(txt).splitlines():
                s = line.strip()
                m_ns = re.match(r"^namespace\s+([A-Za-z0-9_.]+)", s)
                if m_ns:
                    ns_stack.append(m_ns.group(1))
                    continue
                m_end = re.match(r"^end\s+([A-Za-z0-9_.]+)", s)
                if m_end and ns_stack and ns_stack[-1] == m_end.group(1):
                    ns_stack.pop()
                    continue
                m_decl = re.match(r"^(?:theorem|lemma|def|abbrev|structure|inductive)\s+([A-Za-z0-9_']+)", s)
                if m_decl:
                    fqn_map[".".join(ns_stack + [m_decl.group(1)])].add(rel)

    dag_state: dict[str, int] = {}
    def _dfs_cycle(u: str) -> None:
        dag_state[u] = 1
        for v in import_graph.get(u, []):
            if dag_state.get(v, 0) == 1:
                errors.append(f"Import cycle detected: {u} -> {v}")
            elif dag_state.get(v, 0) == 0 and v in import_graph:
                _dfs_cycle(v)
        dag_state[u] = 2

    for mod_name in list(import_graph.keys()):
        if dag_state.get(mod_name, 0) == 0:
            _dfs_cycle(mod_name)

    for fqn, files_set in sorted(fqn_map.items()):
        if len(files_set) > 1:
            errors.append(f"Cross-file FQN collision on `{fqn}`: {sorted(files_set)}")

    # RESEARCH_CLAIMS.csv structural check
    csv_path = ROOT / "RESEARCH_CLAIMS.csv"
    if csv_path.is_file():
        with csv_path.open("r", encoding="utf-8", newline="") as f:
            rows = list(csv.reader(f))
        if not rows or len(rows[0]) != 13:
            errors.append("RESEARCH_CLAIMS.csv: header must have 13 columns")
        else:
            bad_rows = [idx + 1 for idx, r in enumerate(rows) if len(r) != 13]
            if bad_rows:
                errors.append(f"RESEARCH_CLAIMS.csv: malformed column count on rows {bad_rows}")

    if errors:
        for e in errors:
            print(f"FATAL: {e}", file=sys.stderr)
        return 1

    print(
        f"  [OK] audit_static_hygiene.py: {scanned} Lean files clean (0 banned), "
        f"0 orphans, 0 DAG cycles, 0 FQN collisions, {strict_checked} strict modules ({strict_thms}/{strict_thms} #print axioms), RESEARCH_CLAIMS.csv valid"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
