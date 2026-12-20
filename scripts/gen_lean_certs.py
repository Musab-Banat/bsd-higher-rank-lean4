#!/usr/bin/env python3
"""
PARI/GP 5-Gate Certificate -> Pure Lean 4 (v4.36.0) & CSV Bridge
Parses CERT|... records from PARI/GP 2.15.2 and emits:
  1. lean_formalization/BSDRank2/BSDCertificates.lean (zero-Mathlib pure Lean 4)
  2. data/bsd_5gate_certs.csv (machine-readable 5-Gate dataset)
"""
import csv
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
RAW_FILES = [
    ROOT / "data" / "bsd_5gate_raw.txt",
    ROOT / "data" / "bsd_5077a1_raw.txt",
]
OUT_LEAN = ROOT / "lean_formalization" / "BSDRank2" / "BSDCertificates.lean"
OUT_CSV = ROOT / "data" / "bsd_5gate_certs.csv"


def mod_pos(z: int, p: int) -> int:
    return ((z % p) + p) % p


def parse_certs():
    seen = set()
    rows = []
    for rf in RAW_FILES:
        if not rf.exists():
            continue
        for line in rf.read_text(encoding="utf-8", errors="ignore").splitlines():
            if not line.startswith("CERT|"):
                continue
            parts = line.strip().split("|")
            if len(parts) != 17:
                continue
            _, label, N, r, p, ap, tam, tors, isom, gw, sat_ok, sat_qs, sat_det, prec, vL, vreg, rat = parts
            key = (label, int(p))
            if key in seen:
                continue
            seen.add(key)
            l1, al1, l2, al2, l3, al3 = [int(x) for x in gw.split(",")]
            p_int = int(p)
            u3 = (pow(al3, 2, p_int) * pow(l3, -1, p_int)) % p_int
            row = {
                "label": label,
                "N": int(N),
                "rank": int(r),
                "p": p_int,
                "ap": int(ap),
                "tamagawa": int(tam),
                "torsion": int(tors),
                "isogeny_class_size": int(isom),
                "l1": l1, "al1": al1,
                "l2": l2, "al2": al2,
                "l3": l3, "al3": al3,
                "u3": u3,
                "sat_ok": int(sat_ok),
                "sat_primes": sat_qs,
                "sat_det_mod_p": int(sat_det),
                "prec": int(prec),
                "v_Lp": int(vL),
                "v_Reg": int(vreg),
                "ratio_mod_p": int(rat),
            }
            assert row["p"] >= 5
            assert row["N"] % row["p"] != 0
            assert row["ap"] % row["p"] != 0
            assert (row["p"] + 1 - row["ap"]) % row["p"] != 0
            assert row["tamagawa"] % row["p"] != 0
            assert row["torsion"] == 1
            assert row["isogeny_class_size"] == 1
            d1 = mod_pos(al1 * al1 - 4 * l1, p_int)
            d2 = mod_pos(al2 * al2 - 4 * l2, p_int)
            assert mod_pos(al1, p_int) != 0 and d1 != 0 and pow(d1, (p_int - 1) // 2, p_int) == 1
            assert mod_pos(al2, p_int) != 0 and pow(d2, (p_int - 1) // 2, p_int) == p_int - 1
            assert (u3 * l3) % p_int == mod_pos(al3 * al3, p_int)
            assert u3 not in (0, 1, 2, 4) and mod_pos(u3 * u3 - 3 * u3 + 1, p_int) != 0
            assert row["sat_ok"] == 1 and (row["sat_det_mod_p"] % p_int) != 0
            assert row["v_Lp"] == row["v_Reg"]
            assert row["ratio_mod_p"] == 1
            rows.append(row)
    return rows


def write_csv(rows):
    fieldnames = list(rows[0].keys())
    with OUT_CSV.open("w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=fieldnames)
        w.writeheader()
        w.writerows(rows)


def write_lean(rows):
    lines = [
        "/-!",
        "# Higher-Rank Non-CM BSD — 5-Gate Certified Dataset (Lean 4 v4.36.0)",
        "",
        "Zero-Mathlib pure Lean 4.36.0 kernel module compiled in GitHub Actions CI.",
        "PROOF GATE DECLARATION: This file does NOT prove the Birch and Swinnerton-Dyer Conjecture.",
        "-/",
        "",
        "namespace BSDNonCM.Certificates",
        "",
        "def modPos (z : Int) (p : Nat) : Nat :=",
        "  ((z % (p : Int) + (p : Int)) % (p : Int)).toNat",
        "",
        "structure FiveGateCert where",
        "  label            : String",
        "  N                : Nat",
        "  rank             : Nat",
        "  p                : Nat",
        "  ap               : Int",
        "  tamagawa         : Nat",
        "  torsion          : Nat",
        "  isogenyClassSize : Nat",
        "  l1               : Nat",
        "  al1              : Int",
        "  l2               : Nat",
        "  al2              : Int",
        "  l3               : Nat",
        "  al3              : Int",
        "  u3               : Nat",
        "  satPrimes        : List Nat",
        "  satDetModP       : Nat",
        "  prec             : Nat",
        "  v_Lp             : Nat",
        "  v_Reg            : Nat",
        "  ratioModP        : Nat",
        "  deriving DecidableEq, Repr",
        "",
        "def FiveGateCert.gates1to4Valid (c : FiveGateCert) : Bool :=",
        "  let p := c.p",
        "  let gate3 :=",
        "    decide (p ≥ 5) && decide (c.N % p ≠ 0) && decide (modPos c.ap p ≠ 0) &&",
        "    decide (modPos ((p : Int) + 1 - c.ap) p ≠ 0) && decide (c.tamagawa % p ≠ 0) &&",
        "    decide (c.torsion = 1) && decide (c.isogenyClassSize = 1)",
        "  let d1 := modPos (c.al1 * c.al1 - 4 * (c.l1 : Int)) p",
        "  let d2 := modPos (c.al2 * c.al2 - 4 * (c.l2 : Int)) p",
        "  let exp := (p - 1) / 2",
        "  let gate1 :=",
        "    decide (modPos c.al1 p ≠ 0) && decide (d1 ≠ 0) && decide ((d1 ^ exp) % p = 1) &&",
        "    decide (modPos c.al2 p ≠ 0) && decide ((d2 ^ exp) % p = p - 1) &&",
        "    decide (c.u3 < p) && decide ((c.u3 * c.l3) % p = modPos (c.al3 * c.al3) p) &&",
        "    decide (c.u3 ≠ 0 ∧ c.u3 ≠ 1 ∧ c.u3 ≠ 2 ∧ c.u3 ≠ 4) &&",
        "    decide (modPos ((c.u3 : Int) * (c.u3 : Int) - 3 * (c.u3 : Int) + 1) p ≠ 0)",
        "  let gate2 := decide (c.satPrimes.length = c.rank) && decide (c.satDetModP % p ≠ 0)",
        "  let gate4 := decide (c.v_Lp = c.v_Reg) && decide (c.prec ≥ c.v_Lp + 2) && decide (c.ratioModP = 1)",
        "  gate1 && gate2 && gate3 && gate4",
        "",
        "def FiveGateBCSIdentity (c : FiveGateCert) (v_Sha : Nat) : Prop :=",
        "  c.v_Lp = c.v_Reg + v_Sha",
        "",
        "theorem sha_trivial_of_five_gate (c : FiveGateCert) (v_Sha : Nat)",
        "    (hV : c.v_Lp = c.v_Reg) (hBCS : FiveGateBCSIdentity c v_Sha) : v_Sha = 0 := by",
        "  unfold FiveGateBCSIdentity at hBCS",
        "  have h : c.v_Reg + v_Sha = c.v_Reg + 0 := by",
        "    calc",
        "      c.v_Reg + v_Sha = c.v_Lp := hBCS.symm",
        "      _ = c.v_Reg := hV",
        "      _ = c.v_Reg + 0 := (Nat.add_zero c.v_Reg).symm",
        "  exact Nat.add_left_cancel h",
        "",
    ]
    cert_names = []
    for r in rows:
        cname = f"cert_{r['label']}_p{r['p']}"
        cert_names.append(cname)
        sat_list = "[" + ", ".join(r["sat_primes"].split(",")) + "]"
        lines.append(f"def {cname} : FiveGateCert :=")
        lines.append(
            f"  ⟨\"{r['label']}\", {r['N']}, {r['rank']}, {r['p']}, {r['ap']}, "
            f"{r['tamagawa']}, {r['torsion']}, {r['isogeny_class_size']}, "
            f"{r['l1']}, {r['al1']}, {r['l2']}, {r['al2']}, {r['l3']}, {r['al3']}, {r['u3']}, "
            f"{sat_list}, {r['sat_det_mod_p']}, {r['prec']}, {r['v_Lp']}, {r['v_Reg']}, {r['ratio_mod_p']}⟩"
        )
        lines.append(f"theorem {cname}_gates_valid : {cname}.gates1to4Valid = true := by decide")
        lines.append(
            f"theorem sha_trivial_{r['label']}_p{r['p']} (v_Sha : Nat)\n"
            f"    (hBCS : FiveGateBCSIdentity {cname} v_Sha) : v_Sha = 0 :=\n"
            f"  sha_trivial_of_five_gate {cname} v_Sha rfl hBCS"
        )
        lines.append("")
    lines.append("def allFiveGateCerts : List FiveGateCert := [")
    lines.append("  " + ", ".join(cert_names))
    lines.append("]")
    lines.append("theorem all_five_gate_certs_valid : allFiveGateCerts.all FiveGateCert.gates1to4Valid = true := by decide")
    lines.append("end BSDNonCM.Certificates")
    lines.append("")
    OUT_LEAN.write_text("\n".join(lines), encoding="utf-8")


def main():
    rows = parse_certs()
    if not rows:
        print("ERROR: No CERT rows parsed!", file=sys.stderr)
        sys.exit(1)
    write_csv(rows)
    write_lean(rows)
    print(f"SUCCESS: Emitted {len(rows)} 5-Gate certificates to {OUT_LEAN.name} and {OUT_CSV.name}")


if __name__ == "__main__":
    main()
