/* ==========================================================================
   generate_v4_rank3_weierstrass_cap.gp
   --------------------------------------------------------------------------
   Phase V (v4.0.0) Deterministic Certificate Generator (PARI/GP 2.15.4 -> Lean 4.36):
   Emits `/home/antigravity/bsd_rank2_lab/lean_formalization/BSDRank2/Rank3Weierstrass20Census.lean`
   containing:
     1. 20 optimal analytic Rank-3 curves (`5077a1` .. `25451a1`):
        - 20/20 `VerifiedWeierstrassWedgeCert` (E(Q) membership + E(F_l) group-law
          exterior-cube reductions + Matrix-Bezout)
        - 20/20 `HeightPosCert`, 20/20 `PadicRegulatorCert`, 20/20 `LavrikTailCert(M=115)`
        - 20/20 Weierstrass-derived Hecke prefixes (a_n, n <= 115, from point counts)
     2. 50 optimal Rank-2 curves (`389a1` .. `1534b1`, same order as AnalyticCAP50Census):
        - 50/50 `VerifiedWeierstrassWedgeCert`
        - 50/50 Weierstrass-derived Hecke prefixes for `lCert50_k` (n <= 55)
     3. Flagships: `194040co6` (M=320), `194766c4` (M=320), `226005g3` (M=340),
        `234446a1` (M=380), `19047851a1` (M=200 prefix): wedge + Hecke certificates.
   The wedge prime p is the least prime in {5, 7, 11, 13} with p not dividing #E(Q)_tors,
   so that independence in E(Q)/pE(Q) yields rank_Z E(Q) >= r.
   ========================================================================== */

default(parisizemax, 1024000000);
default(realprecision, 115);

OUT = "/home/antigravity/bsd_rank2_lab/lean_formalization/BSDRank2/Rank3Weierstrass20Census.lean";
FD = 0;

w(s) = filewrite1(FD, s);
wl(s) = filewrite(FD, s);

Gr(r, x) = {
  if(x > 55.0, return(0.0));
  if(r == 1, return(eint1(x)));
  return((1 / (r - 1)!) * intnum(t = x, [oo, 1], (log(t / x))^(r - 1) * exp(-t) / t));
};

taylorNumDen(K, num, den) = {
  my(kf = K!, tden = kf * den^K,
     tnum = sum(j = 0, K, (kf \ j!) * num^j * den^(K - j)));
  return([tnum, tden]);
};

emit_int_list(v) = {
  w("[");
  for(i = 1, #v, if(i > 1, w(", ")); w(Str(v[i])));
  w("]");
};

emit_chunked_int_list(v, chunk_sz, indent) = {
  w("[\n");
  my(n = #v, first = 1, s = 1);
  while(s <= n,
    my(e = min(n, s + chunk_sz - 1));
    if(!first, w(",\n"));
    first = 0;
    w(indent);
    emit_int_list(vector(e - s + 1, k, v[s + k - 1]));
    s = e + 1;
  );
  w(" ]");
};

/* --- HeightPosCert builder & emitter (identical to generate_50curve_cap_lean.gp) --- */
emit_height_cert(defname, lbl, E, pts) = {
  my(H = ellheightmatrix(E, pts), r = #pts,
     B = 40, S = 30, H_int = round(H * 2^B), C = matrix(r, r));
  for(i = 1, r,
    for(j = i, r,
      my(s = H[i, j] - sum(k = 1, i - 1, C[k, i] * C[k, j]));
      if(i == j, C[i, i] = sqrt(s), C[i, j] = s / C[i, i]);
    );
  );
  my(W = C^(-1), W_int = round(W * 2^S));
  for(i = 2, r, for(j = 1, i - 1, W_int[i, j] = 0));
  my(G = W_int~ * H_int * W_int, targ = 2^(B + 2*S), Emat = targ * matid(r) - G,
     row_def = vecmax(vector(r, i, sum(j = 1, r, abs(Emat[i, j])))),
     col_def = vecmax(vector(r, j, sum(i = 1, r, abs(Emat[i, j])))),
     bG = max(row_def, col_def),
     wColMax = vecmax(vector(r, j, sum(i = 1, r, abs(W_int[i, j])))),
     wTot = sum(i = 1, r, sum(j = 1, r, abs(W_int[i, j]))),
     margin = bG + 1 * wColMax * wTot);
  if(margin >= targ, error(Str("HeightPosCert failed margin for ", lbl)));
  my(hf = vector(r*r, idx, my(ii = (idx-1)\r + 1, jj = (idx-1)%r + 1); H_int[ii, jj]),
     wf = vector(r*r, idx, my(ii = (idx-1)\r + 1, jj = (idx-1)%r + 1); W_int[ii, jj]));
  wl(Str("def ", defname, " : HeightPosCert :="));
  wl(Str("  { label   := \"", lbl, "\""));
  wl(Str("    r       := ", r));
  wl(Str("    shiftH  := ", B));
  wl(Str("    shiftW  := ", S));
  w("    hFlat   := "); emit_int_list(hf); wl("");
  w("    wFlat   := "); emit_int_list(wf); wl("");
  wl(Str("    boundG  := ", bG));
  wl("    dMax    := 1");
  wl(Str("    wColMax := ", wColMax));
  wl(Str("    wTot    := ", wTot, " }\n"));
};

/* --- PadicRegulatorCert builder & emitter (identical to generate_50curve_cap_lean.gp) --- */
emit_padic_reg_cert(defname, lbl, E, pts, p) = {
  my(r = #pts, prec_probe = 18,
     Hp0 = ellpadicheightmatrix(E, p, prec_probe, pts),
     s20 = ellpadics2(E, p, prec_probe),
     Hord0 = Hp0[1] - s20 * Hp0[2],
     vmin = 9999);
  for(i = 1, r, for(j = 1, r,
    if(Hord0[i, j] != 0, vmin = min(vmin, valuation(Hord0[i, j], p)));
  ));
  my(sh = max(0, -vmin),
     Hs0 = p^sh * Hord0,
     Hint0 = matrix(r, r, i, j, lift(Hs0[i, j] + O(p^14))),
     v_det = valuation(matdet(Hint0), p),
     precK = max(8, v_det + 2),
     prec_gp = max(20, precK + sh + 6),
     Hp = ellpadicheightmatrix(E, p, prec_gp, pts),
     s2 = ellpadics2(E, p, prec_gp),
     Hord = Hp[1] - s2 * Hp[2],
     Hs = p^sh * Hord,
     Hint = matrix(r, r, i, j, lift(Hs[i, j] + O(p^precK))),
     det_h = matdet(Hint),
     v = valuation(det_h, p));
  if(v >= precK, error(Str("PadicRegulatorCert v >= precK for ", lbl)));
  my(u_unit = det_h \ p^v,
     u_inv = lift(Mod(u_unit, p^precK)^(-1)),
     Adj = matadjoint(Hint),
     U = matrix(r, r, i, j, lift(Mod(u_inv * Adj[i, j], p^precK))),
     Q = (U * Hint - p^v * matid(r)) / p^precK);
  if(U * Hint != p^v * matid(r) + p^precK * Q,
    error(Str("Matrix-Bezout identity failed in GP for ", lbl)));
  my(hf = vector(r*r, idx, my(ii = (idx-1)\r + 1, jj = (idx-1)%r + 1); Hint[ii, jj]),
     uf = vector(r*r, idx, my(ii = (idx-1)\r + 1, jj = (idx-1)%r + 1); U[ii, jj]),
     qf = vector(r*r, idx, my(ii = (idx-1)\r + 1, jj = (idx-1)%r + 1); Q[ii, jj]));
  wl(Str("def ", defname, " : PadicRegulatorCert :="));
  wl(Str("  { label     := \"", lbl, " (p=", p, ")\""));
  wl(Str("    r         := ", r));
  wl(Str("    p         := ", p));
  wl(Str("    shiftE    := ", sh));
  wl(Str("    valTarget := ", v));
  wl(Str("    precK     := ", precK));
  w("    hFlat     := "); emit_int_list(hf); wl("");
  w("    uFlat     := "); emit_int_list(uf); wl("");
  w("    qFlat     := "); emit_int_list(qf); wl(" }\n");
};

/* --- LavrikTailCert builder & emitter (identical to generate_50curve_cap_lean.gp) --- */
emit_lavrik_cert(defname, lbl, E, cond, r, M) = {
  my(piLowNum = 314159265358, piLowDen = 100000000000,
     cLowDen = 100000000,
     cExact = 2 * piLowNum / (piLowDen * sqrt(cond)),
     cLowNum = floor(cExact * cLowDen));
  while(cLowNum^2 * piLowDen^2 * cond > 4 * piLowNum^2 * cLowDen^2, cLowNum--);
  my(x0LowNum = (M + 1) * cLowNum,
     kx = 20, kc = 6,
     tx = taylorNumDen(kx, x0LowNum, cLowDen),
     tc = taylorNumDen(kc, cLowNum, cLowDen),
     expX0Den = 100000000,
     expX0Num = (expX0Den * tx[1]) \ tx[2],
     expCDen = 10000000000,
     expCNum = (expCDen * tc[1]) \ tc[2],
     shiftB = 44,
     an = vector(M, n, ellak(E, n)),
     c_fl = 2 * Pi / sqrt(cond),
     qn = vector(M, n, round(2^shiftB * Gr(r, c_fl * n) / n)),
     wErrMax = 2,
     sumErr = 2 * wErrMax * sum(n = 1, M, abs(an[n])),
     sumScaled = sum(n = 1, M, 2 * an[n] * qn[n]),
     tailNum = 4 * expCNum * (cLowDen^r) * expX0Den,
     tailDen = (expCNum - expCDen) * (x0LowNum^r) * expX0Num);
  if(expCDen >= expCNum, error(Str("expCDen >= expCNum for ", lbl)));
  if(sumErr * tailDen + 2^shiftB * tailNum >= abs(sumScaled) * tailDen,
    error(Str("LavrikTailCert gap failed at M=", M, " for ", lbl)));
  wl(Str("def ", defname, " : LavrikTailCert :="));
  wl(Str("  { label     := \"", lbl, "\""));
  wl(Str("    conductor := ", cond));
  wl(Str("    rank      := ", r));
  wl(Str("    cutoffM   := ", M));
  wl(Str("    shiftB    := ", shiftB));
  w("    anChunks  := "); emit_chunked_int_list(an, 20, "                 "); wl("");
  w("    qChunks   := "); emit_chunked_int_list(qn, 20, "                 "); wl("");
  wl(Str("    wErrMax   := ", wErrMax));
  wl(Str("    piLowNum  := ", piLowNum));
  wl(Str("    piLowDen  := ", piLowDen));
  wl(Str("    cLowNum   := ", cLowNum));
  wl(Str("    cLowDen   := ", cLowDen));
  wl(Str("    expX0Num  := ", expX0Num));
  wl(Str("    expX0Den  := ", expX0Den));
  wl(Str("    kx        := ", kx));
  wl(Str("    expCNum   := ", expCNum));
  wl(Str("    expCDen   := ", expCDen));
  wl(Str("    kc        := ", kc, " }\n"));
};

/* --- Wedge prime: least p in {5,7,11,13} not dividing #E(Q)_tors --- */
wedge_prime(E) = {
  my(t = elltors(E)[1]);
  my(cands = [5, 7, 11, 13]);
  for(i = 1, #cands, if(t % cands[i] != 0, return(cands[i])));
  error("No wedge prime found");
};

/* --- Exact (u, v, d) representation of a rational point (u/d^2, v/d^3) --- */
rat_pt_uvd(P) = {
  my(den = denominator(P[1]), d = sqrtint(den));
  if(d^2 != den, error(Str("x-denominator not a square: ", P)));
  my(u = P[1] * d^2, v = P[2] * d^3);
  if(denominator(u) != 1 || denominator(v) != 1, error(Str("Non-integral (u,v) for ", P)));
  return([u, v, d]);
};

/* --- VerifiedWeierstrassWedgeCert builder & emitter (E(F_l) discrete logs mod p) --- */
emit_weier_wedge_cert(defname, lbl, E, pts, p) = {
  my(r = #pts, ainv = [E.a1, E.a2, E.a3, E.a4, E.a6], disc = E.disc,
     dens = vector(r, j, denominator(pts[j][1])),
     rows = List(), primesL = List(), tors = List(), curRank = 0);
  if(!ellisoncurve(E, pts), error(Str("Generators not on curve for ", lbl)));
  forprime(l = 3, 397,
    if(curRank == r, break);
    if(disc % l == 0, next);
    my(bad = 0);
    for(j = 1, r, if(dens[j] % l == 0, bad = 1));
    if(bad, next);
    my(card = l + 1 - ellap(E, l));
    if(card % p != 0 || (card / p) % p == 0, next);
    my(El = ellinit(ainv, l), m = card / p, g = [0], found = 0);
    for(x = 0, l - 1,
      my(ys = ellordinate(El, x));
      if(#ys > 0,
        my(Q = ellmul(El, [Mod(x, l), ys[1]], m));
        if(Q != [0], g = Q; found = 1; break);
      );
    );
    if(!found, error(Str("No order-p point at l=", l, " for ", lbl)));
    my(row = vector(r));
    for(j = 1, r,
      my(Pj = [Mod(pts[j][1], l), Mod(pts[j][2], l)], T = ellmul(El, Pj, m), k = -1);
      for(t = 0, p - 1, if(ellmul(El, g, t) == T, k = t; break));
      if(k < 0, error(Str("Discrete log failed at l=", l, " for ", lbl)));
      row[j] = k;
    );
    my(nr = #rows + 1, Mtry = matrix(nr, r, i, j, if(i < nr, rows[i][j], row[j])));
    if(matrank(Mtry * Mod(1, p)) == nr,
      listput(rows, row);
      listput(primesL, l);
      listput(tors, [lift(g[1]), lift(g[2])]);
      curRank = nr;
    );
  );
  if(curRank != r, error(Str("Wedge rank deficiency for ", lbl)));
  my(Mm = matrix(r, r, i, j, rows[i][j]),
     U = lift((Mm * Mod(1, p))^(-1)),
     Qm = (U * Mm - matid(r)) / p);
  if(U * Mm != matid(r) + p * Qm, error(Str("Wedge Bezout failed for ", lbl)));
  for(i = 1, r, for(j = 1, r, if(denominator(Qm[i, j]) != 1, error(Str("Non-integral Q for ", lbl)))));
  my(mf = vector(r*r, idx, my(ii = (idx-1)\r + 1, jj = (idx-1)%r + 1); Mm[ii, jj]),
     uf = vector(r*r, idx, my(ii = (idx-1)\r + 1, jj = (idx-1)%r + 1); U[ii, jj]),
     qf = vector(r*r, idx, my(ii = (idx-1)\r + 1, jj = (idx-1)%r + 1); Qm[ii, jj]));
  wl(Str("def ", defname, " : VerifiedWeierstrassWedgeCert :="));
  wl(Str("  { label     := \"", lbl, "\""));
  wl(Str("    model     := { a1 := ", ainv[1], ", a2 := ", ainv[2], ", a3 := ", ainv[3],
         ", a4 := ", ainv[4], ", a6 := ", ainv[5], " }"));
  wl(Str("    r         := ", r));
  wl(Str("    p         := ", p));
  w("    gens      := [ ");
  for(j = 1, r,
    my(t = rat_pt_uvd(pts[j]));
    if(j > 1, w(", "));
    w(Str("{ u := ", t[1], ", v := ", t[2], ", d := ", t[3], " }"));
  );
  wl(" ]");
  w("    auxPrimes := "); emit_int_list(Vec(primesL)); wl("");
  w("    torsGens  := [");
  for(i = 1, r, if(i > 1, w(", ")); w(Str("(", tors[i][1], ", ", tors[i][2], ")")));
  wl("]");
  w("    mFlat     := "); emit_int_list(mf); wl("");
  w("    uFlat     := "); emit_int_list(uf); wl("");
  w("    qFlat     := "); emit_int_list(qf); wl(" }\n");
};

/* --- Emit batched `List X` defs + `by decide` validity lemmas --- */
emit_batches(prefix, typ, elemPrefix, n, bsz, pred) = {
  my(nb = n \ bsz);
  for(b = 1, nb,
    my(s = (b - 1)*bsz + 1, e = b*bsz);
    w(Str("def ", prefix, "_", b, " : List ", typ, " :=\n  [ "));
    for(k = s, e, if(k > s, w(", ")); w(Str(elemPrefix, k)));
    wl(" ]");
    wl(Str("theorem ", prefix, "_", b, "_valid : ", prefix, "_", b, ".all ", pred, " = true := by decide\n"));
  );
};

emit_pair_batches(prefix, leftPrefix, rightPrefix, n, bsz, chunkSz) = {
  my(nb = n \ bsz);
  for(b = 1, nb,
    my(s = (b - 1)*bsz + 1, e = b*bsz);
    w(Str("def ", prefix, "_", b, " : List (VerifiedWeierstrassWedgeCert × LavrikTailCert) :=\n  [ "));
    for(k = s, e, if(k > s, w(", ")); w(Str("(", leftPrefix, k, ", ", rightPrefix, k, ")")));
    wl(" ]");
    wl(Str("theorem ", prefix, "_", b, "_valid : ", prefix, "_", b,
           ".all (fun x => heckeFromWedge ", chunkSz, " x.1 x.2) = true := by decide\n"));
  );
};

concat_names(prefix, nb) = {
  my(s = Str(prefix, "_1"));
  for(b = 2, nb, s = Str(s, " ++ ", prefix, "_", b));
  return(s);
};

nested_proof(prefix, nb) = {
  my(s = Str(prefix, "_1_valid"));
  for(b = 2, nb, s = Str("⟨", s, ", ", prefix, "_", b, "_valid⟩"));
  return(s);
};

emit_headline(thmNo, thmName, doc, allName, typ, prefix, nb, n, pred) = {
  wl(Str("def ", allName, " : List ", typ, " :="));
  wl(Str("  ", concat_names(prefix, nb), "\n"));
  wl(Str("/-- **Theorem 25.", thmNo, " (`", thmName, "`):**"));
  wl(Str("    ", doc, " -/"));
  wl(Str("theorem ", thmName, " :"));
  wl(Str("    ", allName, ".length = ", n, " ∧"));
  wl(Str("    ", allName, ".all ", pred, " = true := by"));
  wl("  refine ⟨by decide, ?_⟩");
  wl(Str("  simp only [", allName, ", List.all_append, Bool.and_eq_true]"));
  wl(Str("  exact ", nested_proof(prefix, nb), "\n"));
};

{
  printf("Generating %s ...\n", OUT);
  FD = fileopen(OUT, "w");

  wl("/-");
  wl("  BSDRank2/Rank3Weierstrass20Census.lean");
  wl("  ======================================");
  wl("  Auto-generated by `generate_v4_rank3_weierstrass_cap.gp` (PARI/GP 2.15.4 -> Lean 4.36).");
  wl("  100% sorry-free, zero custom axioms: 100% kernel `by decide` verified.\n");
  wl("  Contents:");
  wl("    [1] 20 optimal analytic Rank-3 curves (`5077a1`..`25451a1`): Weierstrass wedge,");
  wl("        height positivity, p-adic regulator, Lavrik L'''(E,1) != 0 (M=115), and");
  wl("        Weierstrass-derived Hecke prefixes (a_n from E(F_p) point counts).");
  wl("    [2] 50 optimal Rank-2 curves (`389a1`..`1534b1`): Weierstrass wedge certificates");
  wl("        and Weierstrass-derived Hecke prefixes for the `lCert50_k` Dirichlet data (M=55).");
  wl("    [3] Flagships `194040co6`, `194766c4`, `226005g3` (#Sha = 4), `234446a1` (rank 4),");
  wl("        `19047851a1` (rank 5): wedge + Hecke certificates (M = 320/320/340/380/200).");
  wl("  Wedge prime p: least prime in {5,7,11,13} with p not dividing #E(Q)_tors.");
  wl("-/\n");
  wl("import BSDRank2.WeierstrassHeckeCAP");
  wl("import BSDRank2.HeightPositivity");
  wl("import BSDRank2.AnalyticLFunctionCAP");
  wl("import BSDRank2.PadicRegulatorCAP");
  wl("import BSDRank2.AnalyticCAPCertificates");
  wl("import BSDRank2.AnalyticCAP50Census\n");
  wl("namespace BSDRank2\n");
  wl("/-- Weierstrass-derived Hecke check of a `LavrikTailCert`'s Dirichlet prefix `a_1..a_M`");
  wl("    (`M = cutoffM`) against the model of a `VerifiedWeierstrassWedgeCert`. -/");
  wl("def heckeFromWedge (chunkSz : Nat) (W : VerifiedWeierstrassWedgeCert) (L : LavrikTailCert) : Bool :=");
  wl("  verifyHeckeChunks W.model L.conductor chunkSz qrMaskBST400 L.anChunks L.cutoffM\n");

  /* === PART 1: 20 Optimal Rank-3 Curves === */
  wl("/-! ## Part 1: 20 Optimal Analytic Rank-3 Curves (`5077a1` .. `25451a1`) -/\n");
  cnt3 = 0;
  last3 = "";
  forell(c, 5077, 26000,
    if(cnt3 < 20 && #c[3] == 3 && ellconvertname(c[1])[3] == 1,
      cnt3++;
      my(lbl = c[1], E = ellinit(c[2]), cond = ellglobalred(E)[1], pts = c[3], p_ord = 0);
      forprime(p = 5, 200,
        if(cond % p != 0 && ellap(E, p) % p != 0, p_ord = p; break);
      );
      if(p_ord == 0, error(Str("No ordinary prime for ", lbl)));
      printf("  [Rank-3 %d/20] %s (p_ord=%d)...\n", cnt3, lbl, p_ord);
      emit_weier_wedge_cert(Str("r3Wedge_", cnt3), lbl, E, pts, wedge_prime(E));
      emit_height_cert(Str("r3Height_", cnt3), lbl, E, pts);
      emit_padic_reg_cert(Str("r3PadicReg_", cnt3), lbl, E, pts, p_ord);
      emit_lavrik_cert(Str("r3Lavrik_", cnt3), lbl, E, cond, 3, 115);
      last3 = lbl;
    );
  );
  if(cnt3 != 20, error("Expected 20 Rank-3 curves!"));
  printf("  Rank-3 census ends at %s\n", last3);

  emit_batches("r3WedgeBatch", "VerifiedWeierstrassWedgeCert", "r3Wedge_", 20, 5,
               "(VerifiedWeierstrassWedgeCert.isValid qrMaskBST400)");
  emit_headline(1, "all_20_rank3_weierstrass_wedge_certified",
    "All 20 optimal Rank-3 curves: generators lie on `E(Q)`, `Δ ≠ 0`, and the `E(F_l)` exterior-cube reduction matrix is invertible mod `p`.",
    "allR3WedgeCerts", "VerifiedWeierstrassWedgeCert", "r3WedgeBatch", 4, 20,
    "(VerifiedWeierstrassWedgeCert.isValid qrMaskBST400)");

  emit_batches("r3HeightBatch", "HeightPosCert", "r3Height_", 20, 5, "HeightPosCert.isValid");
  emit_headline(2, "all_20_rank3_height_pos_certified",
    "All 20 optimal Rank-3 curves have kernel-certified positive-definite Néron–Tate height matrices (`Reg(E/Q) > 0`).",
    "allR3HeightCerts", "HeightPosCert", "r3HeightBatch", 4, 20, "HeightPosCert.isValid");

  emit_batches("r3PadicRegBatch", "PadicRegulatorCert", "r3PadicReg_", 20, 5, "PadicRegulatorCert.isValid");
  emit_headline(3, "all_20_rank3_padic_reg_certified",
    "All 20 optimal Rank-3 curves have kernel-certified non-singular Schneider `p`-adic regulators (`Reg_p ≠ 0`).",
    "allR3PadicRegCerts", "PadicRegulatorCert", "r3PadicRegBatch", 4, 20, "PadicRegulatorCert.isValid");

  emit_batches("r3LavrikBatch", "LavrikTailCert", "r3Lavrik_", 20, 5, "LavrikTailCert.isValid");
  emit_headline(4, "all_20_rank3_lavrik_l3_nonzero_certified",
    "All 20 optimal Rank-3 curves satisfy the kernel-verified Lavrik tail bound `L'''(E,1)/3! ≠ 0` (`M = 115`).",
    "allR3LavrikCerts", "LavrikTailCert", "r3LavrikBatch", 4, 20, "LavrikTailCert.isValid");

  emit_pair_batches("r3HeckeBatch", "r3Wedge_", "r3Lavrik_", 20, 5, 20);
  emit_headline(5, "all_20_rank3_hecke_from_weierstrass_certified",
    "For all 20 Rank-3 curves, the Lavrik Dirichlet prefix `a_1..a_115` is derived from the Weierstrass model (point counts + Hecke recurrences).",
    "allR3HeckePairs", "(VerifiedWeierstrassWedgeCert × LavrikTailCert)", "r3HeckeBatch", 4, 20,
    "(fun x => heckeFromWedge 20 x.1 x.2)");

  /* === PART 2: 50 Optimal Rank-2 Curves === */
  wl("/-! ## Part 2: 50 Optimal Rank-2 Curves (`389a1` .. `1534b1`) -/\n");
  cnt2 = 0;
  forell(c, 389, 10000,
    if(cnt2 < 50 && #c[3] == 2 && ellconvertname(c[1])[3] == 1,
      cnt2++;
      my(lbl = c[1], E = ellinit(c[2]), pts = c[3]);
      if(cnt2 % 10 == 1, printf("  [Rank-2 Wedge] batch %d/5 (starting %s)...\n", (cnt2\10)+1, lbl));
      emit_weier_wedge_cert(Str("r2WeierWedge_", cnt2), lbl, E, pts, wedge_prime(E));
    );
  );
  if(cnt2 != 50, error("Expected 50 Rank-2 curves!"));

  emit_pair_batches("r2HeckeBatch", "r2WeierWedge_", "lCert50_", 50, 10, 20);
  emit_headline(6, "all_50_rank2_hecke_from_weierstrass_certified",
    "For all 50 Rank-2 census curves, the `lCert50_k` Dirichlet prefix `a_1..a_55` is derived from the Weierstrass model.",
    "allR2HeckePairs", "(VerifiedWeierstrassWedgeCert × LavrikTailCert)", "r2HeckeBatch", 5, 50,
    "(fun x => heckeFromWedge 20 x.1 x.2)");

  emit_batches("r2WedgeBatch", "VerifiedWeierstrassWedgeCert", "r2WeierWedge_", 50, 10,
               "(VerifiedWeierstrassWedgeCert.isValid qrMaskBST400)");
  emit_headline(7, "all_50_rank2_weierstrass_wedge_certified",
    "All 50 Rank-2 census curves: generators lie on `E(Q)`, `Δ ≠ 0`, and the `E(F_l)` exterior-square reduction is invertible mod `p`.",
    "allR2WedgeCerts", "VerifiedWeierstrassWedgeCert", "r2WedgeBatch", 5, 50,
    "(VerifiedWeierstrassWedgeCert.isValid qrMaskBST400)");

  /* === PART 3: Flagships === */
  wl("/-! ## Part 3: `#Sha = 4`, Rank-4 and Rank-5 Flagships -/\n");
  flag = [
    ["194040co6", [0,0,0,-456382227,-3752677112114], [[255990,129052966],[618065/16,385385049/64]], 320],
    ["194766c4",  [1,0,0,-2077504,-1152726172],      [[5488,388078],[15424,1899178]],               320],
    ["226005g3",  [1,1,1,-268695,67104702],          [[620,11493],[4890,337721]],                   340],
    ["234446a1",  [1,-1,0,-79,289],                  [[6,-1],[4,3],[5,-2],[8,7]],                   380],
    ["19047851a1",[0,0,1,-79,342],                   [[-10,11],[-8,21],[-7,23],[-6,24],[-3,23]],    200]
  ];
  for(i = 1, #flag,
    my(lbl = flag[i][1], E = ellinit(flag[i][2]), pts = flag[i][3]);
    printf("  [Flagship %d/5] %s...\n", i, lbl);
    emit_weier_wedge_cert(Str("weierWedge_", lbl), lbl, E, pts, wedge_prime(E));
  );
  for(i = 1, #flag,
    my(lbl = flag[i][1], M = flag[i][4]);
    wl(Str("theorem weierWedge_", lbl, "_valid : weierWedge_", lbl, ".isValid qrMaskBST400 = true := by decide"));
    wl(Str("theorem hecke_", lbl, "_weierstrass_ok :"));
    wl(Str("    verifyHeckeChunks weierWedge_", lbl, ".model certLavrik_", lbl, ".conductor 50 qrMaskBST400"));
    wl(Str("      certLavrik_", lbl, ".anChunks ", M, " = true := by decide\n"));
  );
  wl("/-- **Theorem 25.8 (`high_rank_and_sha4_weierstrass_hecke_wedge_certified`):**");
  wl("    The three `#Sha = 4` Rank-2 curves, the Rank-4 curve `234446a1`, and the Rank-5 curve");
  wl("    `19047851a1` carry kernel-verified Weierstrass wedge certificates, and their Lavrik");
  wl("    Dirichlet prefixes (`M = 320, 320, 340, 380, 200`) are derived from the Weierstrass model. -/");
  wl("theorem high_rank_and_sha4_weierstrass_hecke_wedge_certified :");
  for(i = 1, #flag,
    my(lbl = flag[i][1], M = flag[i][4]);
    wl(Str("    weierWedge_", lbl, ".isValid qrMaskBST400 = true ∧"));
    w(Str("    verifyHeckeChunks weierWedge_", lbl, ".model certLavrik_", lbl, ".conductor 50 qrMaskBST400 certLavrik_", lbl, ".anChunks ", M, " = true"));
    if(i < #flag, wl(" ∧"), wl(" :="));
  );
  w("  ⟨");
  for(i = 1, #flag,
    my(lbl = flag[i][1]);
    if(i > 1, w(",\n   "));
    w(Str("weierWedge_", lbl, "_valid, hecke_", lbl, "_weierstrass_ok"));
  );
  wl("⟩\n");

  wl("end BSDRank2");
  fileclose(FD);
  printf("Wrote %s successfully!\n", OUT);
}
quit;
