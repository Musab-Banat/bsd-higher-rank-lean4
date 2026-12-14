\\ Provenance and Independent Verification Script for BSD Rank-2 Project
\\ Runs cleanly with: gp -q -f < src/gp/export_and_verify_inputs.gp
default(parisize, 64M);
default(parisizemax, 512M);

FAIL_COUNT = 0;

assert_eq(label, got, expected) = {
  if(got != expected,
    printf("FAIL [%s]: got=%s expected=%s\n", label, Str(got), Str(expected));
    FAIL_COUNT++;
  );
};

xi_mod(tab, N, c, d) = {
  c = c % N; d = d % N;
  if(c == 0, return(0));
  tab[((d * lift(Mod(c, N)^(-1))) % N) + 1];
};

cf_eval_tab(tab, N, num, den) = {
  if(den == 0, return(0));
  if(den < 0, num = -num; den = -den);
  num = num % den;
  if(num == 0, return(0));
  my(x = den, y = num, qm2 = 0, qm1 = 1, sgn = 1, acc = 0);
  while(y != 0,
    my(a = x \ y, r = x % y);
    my(qk = (a * qm1 + qm2) % N);
    my(dk = if(sgn > 0, qm1, (N - qm1) % N));
    acc += xi_mod(tab, N, qk, dk);
    x = y; y = r; qm2 = qm1; qm1 = qk; sgn = -sgn;
  );
  acc;
};

verify_p1_table(nm, ainv, sc) = {
  my(fname = Str("data/p1_", nm, ".txt"));
  my(E = ellinit(ainv), N = ellglobalred(E)[1], a2 = ellap(E, 2));
  my([W, xplus] = msfromell(E, 1));
  my(tab = vector(N, i, sc * mseval(W, xplus, [0, (i - 1) / N])));
  my(fvec = readvec(fname));
  my(fN = fvec[1], ftab = fvec[2..#fvec]);
  assert_eq(Str(nm, ":N"), fN, N);
  assert_eq(Str(nm, ":len"), #ftab, N);

  my(diffs = 0);
  for(i = 1, N, if(tab[i] != ftab[i], diffs++));
  assert_eq(Str(nm, ":entries"), diffs, 0);

  \\ Exact byte-for-byte text serialization & SHA-256 check
  my(out = Str(N, "\n"));
  for(i = 1, N, out = Str(out, tab[i], "\n"));
  my(disk_bytes = readstr(fname));
  my(sha_disk = externstr(Str("sha256sum ", fname))[1]);
  my(tmpf = Str("/tmp/regen_p1_", nm, ".txt"));
  write(tmpf, N);
  for(i = 1, N, write(tmpf, tab[i]));
  my(cmp_rc = system(Str("cmp -s ", tmpf, " ", fname)));
  system(Str("rm -f ", tmpf));
  assert_eq(Str(nm, ":byte_for_byte"), cmp_rc, 0);

  \\ Manin 2-term, 3-term, plus-involution, and pure-CF T_2 over P^1(F_N)
  my(err2 = 0, err3 = 0, erri = 0, errT2 = 0);
  my(base_half = cf_eval_tab(tab, N, 1, 2));
  for(d = 0, N - 1,
    if(xi_mod(tab, N, 1, d) + xi_mod(tab, N, d, -1) != 0, err2++);
    if(xi_mod(tab, N, 1, d) + xi_mod(tab, N, d, -(1 + d)) + xi_mod(tab, N, -(1 + d), 1) != 0, err3++);
    if(xi_mod(tab, N, 1, -d) != xi_mod(tab, N, 1, d), erri++);
    my(lhs = cf_eval_tab(tab, N, 2 * d, N) + cf_eval_tab(tab, N, d, 2 * N) + cf_eval_tab(tab, N, d + N, 2 * N) - base_half);
    if(lhs != a2 * tab[d + 1], errT2++);
  );
  assert_eq(Str(nm, ":err2"), err2, 0);
  assert_eq(Str(nm, ":err3"), err3, 0);
  assert_eq(Str(nm, ":erri"), erri, 0);
  assert_eq(Str(nm, ":errT2"), errT2, 0);
  printf("  [OK] %-5s (N=%3d, sc=%d, a2=%2d): byte-for-byte MATCH (%s) | err2=%d, err3=%d, erri=%d, errT2=%d\n",
         nm, N, sc, a2, strsplit(sha_disk, " ")[1], err2, err3, erri, errT2);
};

odd_step(ww, off) = ww[off+2]*ww[off]^3 - ww[off-1]*ww[off+1]^3;
evn_step(ww, off, inv2) = ww[off]*(ww[off+2]*ww[off-1]^2 - ww[off-2]*ww[off+1]^2)*inv2;

div_ladder(E, Q, m, M) = {
  my(x = Mod(Q[1], M), y = Mod(Q[2], M));
  my(b2 = E.b2, b4 = E.b4, b6 = E.b6, b8 = E.b8);
  my(p2 = 2*y + E.a1*x + E.a3);
  my(inv2 = (p2)^(-1));
  my(p3 = 3*x^4 + b2*x^3 + 3*b4*x^2 + 3*b6*x + b8);
  my(p4 = p2 * (2*x^6 + b2*x^5 + 5*b4*x^4 + 10*b6*x^3 + 10*b8*x^2 + (b2*b8 - b4*b6)*x + (b4*b8 - b6^2)));
  my(p5 = p4 * p2^3 - p3^3);
  my(w = [-p2, Mod(-1, M), Mod(0, M), Mod(1, M), p2, p3, p4, p5]);
  my(bits = binary(m));
  for(i = 2, #bits,
    if(bits[i] == 0,
      w = [odd_step(w,2), evn_step(w,3,inv2), odd_step(w,3), evn_step(w,4,inv2), odd_step(w,4), evn_step(w,5,inv2), odd_step(w,5), evn_step(w,6,inv2)];
    ,
      w = [evn_step(w,3,inv2), odd_step(w,3), evn_step(w,4,inv2), odd_step(w,4), evn_step(w,5,inv2), odd_step(w,5), evn_step(w,6,inv2), odd_step(w,6)];
    );
  );
  w;
};

hp_ss_div(E, Q, p) = {
  my(M = p^2, m = p + 1);
  my(w = div_ladder(E, Q, m, M));
  my(x = Mod(Q[1], M));
  my(phi = x*w[4]^2 - w[3]*w[5]);
  my(num_om = w[6]*w[3]^2 - w[2]*w[5]^2);
  my(om = (num_om - (E.a1*phi + E.a3*w[4]^2)*w[4]*Mod(1, M)) / 2);
  my(u = lift(-om * phi^(-1)));
  my(lg = lift(2 * log(u + O(p^2))));
  (lg \ p) % p;
};

mtt_verify(nm, ainv, p, n_lvl, expected_c2) = {
  my(E = ellinit(ainv), ap = ellap(E, p), [W, xplus] = msfromell(E, 1));
  my(prec = n_lvl + 2);
  my(alpha = padicappr('x^2 - ap*'x + p, ap + O(p^prec))[1]);
  if(valuation(alpha, p) != 0, alpha = ap - alpha);
  my(ainv_p = alpha^(-1));
  my(Q = p^n_lvl, Qm1 = p^(n_lvl - 1));
  my(an = ainv_p^n_lvl, an1 = ainv_p^(n_lvl + 1));
  my(gam = 1 + p, lg = log(gam + O(p^prec)));
  my(L0 = 0 + O(p^n_lvl), L1 = 0 + O(p^n_lvl), L2 = 0 + O(p^n_lvl));
  for(c = 1, p - 1,
    my(wc = teichmuller(c + O(p^prec)));
    my(gpow = 1 + O(p^prec));
    for(j = 0, p^(n_lvl - 1) - 1,
      my(r = lift(truncate(wc * gpow)) % Q);
      my(mu = an * mseval(W, xplus, [oo, r / Q]) - an1 * mseval(W, xplus, [oo, r / Qm1]));
      L0 += mu;
      L1 += mu * j;
      L2 += mu * (j * (j - 1) / 2);
      gpow *= gam;
    );
  );
  my(sc_real = if(E.disc > 0, 2, 1));
  my(L0v = (lift(truncate(L0)) / sc_real) % Qm1);
  my(L1v = (lift(truncate(L1)) / sc_real) % Qm1);
  my(L2v = (lift(truncate(L2)) / sc_real) % Qm1);
  my(R = ellpadicregulator(E, p, prec, E.gen));
  my(rhs = lift(truncate((1 - ainv_p)^2 * R / lg^2)) % Qm1);
  assert_eq(Str(nm, "@", p, ":L0"), L0v, 0);
  assert_eq(Str(nm, "@", p, ":L1"), L1v, 0);
  assert_eq(Str(nm, "@", p, ":L2_vs_Reg"), L2v, rhs);
  assert_eq(Str(nm, "@", p, ":L2_vs_exp"), L2v, expected_c2);
  printf("  [OK] %-5s @ p=%2d (n=%d, ap=%2d, Q_n=%3d): L0=%d, L1=%d, L2=%3d == rhs=%3d (mod %d)\n",
         nm, p, n_lvl, ap, Qm1, L0v, L1v, L2v, rhs, Qm1);
};

check_c2_mod_p2(nm, ainv, p, expected_ap, expected_c2) = {
  my(E = ellinit(ainv), ap = ellap(E, p));
  assert_eq(Str(nm, "@", p, ":ap"), ap, expected_ap);
  my(alpha = padicappr('x^2 - ap*'x + p, ap + O(p^4))[1]);
  if(valuation(alpha, p) != 0, alpha = ap - alpha);
  my(R = ellpadicregulator(E, p, 4, E.gen));
  my(mult = (1 - 1 / alpha)^2);
  my(lg = log(1 + p + O(p^4)));
  my(c2 = lift((mult * R / lg^2) + O(p^2)));
  assert_eq(Str(nm, "@", p, ":c2_mod_p2"), c2, expected_c2);
  printf("  [OK] %-5s @ p=%5d (a_p=%4d): c_2 mod p^2 = %8d (= %5d * p) == expected\n",
         nm, p, ap, c2, c2 \ p);
};

{
print("=== 1. P^1(F_N) Modular Symbol Provenance, Regeneration & Manin/T_2 Audit ===");
verify_p1_table("389a1", [0,1,1,-2,0],   1);
verify_p1_table("433a1", [1,0,0,0,1],    2);
verify_p1_table("563a1", [1,1,1,-15,16], 2);
verify_p1_table("571b1", [0,1,1,-4,2],   2);
verify_p1_table("643a1", [1,0,0,-4,3],   2);
verify_p1_table("709a1", [0,-1,1,-2,0],  1);
verify_p1_table("997b1", [0,-1,1,-5,-3], 1);
verify_p1_table("997c1", [0,-1,1,-24,54],1);

print("\n=== 2. 28 Supersingular Primes of 389a1 < 100,000 vs supersing_all.cpp & PARI ===");
E389 = ellinit([0,1,1,-2,0]);
P1 = [0,0]; P2 = [1,0]; P3 = elladd(E389, P1, P2);
lines = externstr("python3 -c 'import re; txt=open(\"src/cpp/supersing_all.cpp\").read(); m=re.search(r\"TARGETS\\[.*?\\]\\s*=\\s*\\{(.*?)\\};\", txt, re.S); print(\"\\n\".join(f\"{a},{b}\" for a,b in re.findall(r\"\\{\\s*(\\d+)\\s*,\\s*(\\d+)\\s*\\}\", m.group(1))))'");
assert_eq("ss:count", #lines, 28);
ss_idx = 0; ss_diffs = 0;
forprime(p = 5, 100000,
  if(p != 389 && ellap(E389, p) == 0,
    ss_idx++;
    my(h11 = hp_ss_div(E389, P1, p));
    my(h22 = hp_ss_div(E389, P2, p));
    my(h33 = hp_ss_div(E389, P3, p));
    my(h12 = ((h33 - h11 - h22) * ((p + 1) \ 2)) % p);
    my(reg = (h11 * h22 - h12^2) % p);
    my(cpp = eval(Str("[", lines[ss_idx], "]")));
    if(cpp[1] != p || cpp[2] != reg, ss_diffs++; print("SS MISMATCH at idx=", ss_idx, " p=", p, " reg=", reg, " cpp=", cpp));
    if(p <= 1049,
      my(pari_r1 = (lift(ellpadicregulator(E389, p, 3, [P1, P2])[1]) \ p^2) % p);
      assert_eq(Str("ss_pari:", p), reg, pari_r1);
      printf("  [OK] ss #%2d p=%5d: divpoly Reg/p^2 mod p = %5d == PARI %5d == C++ %5d\n", ss_idx, p, reg, pari_r1, cpp[2]);
    ,
      printf("  [OK] ss #%2d p=%5d: divpoly Reg/p^2 mod p = %5d == C++ %5d\n", ss_idx, p, reg, cpp[2]);
    );
  );
);
assert_eq("ss:total_idx", ss_idx, 28);
assert_eq("ss:cpp_diffs", ss_diffs, 0);

print("\n=== 3. Extension [48,859 .. 50,000) on 389a1: 109 Primes (0 Supersingular, 0 Anomalous) ===");
cnt_ext = 0; cnt_ss = 0; cnt_anom = 0;
ext_list = [];
forprime(p = 48859, 49999,
  my(ap = ellap(E389, p));
  cnt_ext++;
  if(ap == 0, cnt_ss++);
  if(ap == 1, cnt_anom++);
  ext_list = concat(ext_list, [[p, ap]]);
  if(cnt_ext <= 10 || cnt_ext > 99, printf("  #%3d p=%5d a_p=%4d\n", cnt_ext, p, ap));
);
assert_eq("ext:count", cnt_ext, 109);
assert_eq("ext:ss", cnt_ss, 0);
assert_eq("ext:anom", cnt_anom, 0);
printf("  [OK] Verified %d primes in [48859..50000): %d supersingular, %d anomalous; pi(50000)=%d, nextprime(50000)=%d\n",
       cnt_ext, cnt_ss, cnt_anom, primepi(50000), nextprime(50000));

print("\n=== 4. Exact Mazur-Tate-Teitelbaum (MTT) & 563a1 E(Q_5)[5] = 0 ===");
mtt_verify("709a1", [0,-1,1,-2,0],   11, 3, 75);
mtt_verify("709a1", [0,-1,1,-2,0],   5,  4, 60);
mtt_verify("709a1", [0,-1,1,-2,0],   7,  4, 98);
mtt_verify("563a1", [1,1,1,-15,16],  5,  4, 110);
E563 = ellinit([1,1,1,-15,16]);
P_563_tors = [1, 1];
assert_eq("563a1:ison", ellisoncurve(E563, P_563_tors), 1);
Q5P = ellmul(E563, P_563_tors, 5);
assert_eq("563a1:v5_5P", valuation(Q5P[1], 5), -2);
printf("  [OK] 563a1@5 torsion check: 5*[1,1] = [%s, ...] has v_5(x) = -2 (in E_1 \\ E_2) ==> E_563(Q_5)[5] = 0\n", Str(Q5P[1]));

print("\n=== 5. All 12 expected_c2_mod_p2 Targets for ps_general Verified Against PARI ===");
check_c2_mod_p2("433a1", [1,0,0,0,1],     7,     -3,   20);
check_c2_mod_p2("433a1", [1,0,0,0,1],     11,    -4,   17);
check_c2_mod_p2("433a1", [1,0,0,0,1],     13,    -5,   39);
check_c2_mod_p2("997c1", [0,-1,1,-24,54], 5,     -2,   1);
check_c2_mod_p2("997c1", [0,-1,1,-24,54], 7,     -4,   18);
check_c2_mod_p2("997c1", [0,-1,1,-24,54], 37,    4,    666);
check_c2_mod_p2("997c1", [0,-1,1,-24,54], 811,   -8,   637446);
check_c2_mod_p2("571b1", [0,1,1,-4,2],    7,     -4,   18);
check_c2_mod_p2("571b1", [0,1,1,-4,2],    4211,  -105, 15509113);
check_c2_mod_p2("563a1", [1,1,1,-15,16],  7,     -5,   19);
check_c2_mod_p2("563a1", [1,1,1,-15,16],  4723,  70,   22117809);
check_c2_mod_p2("563a1", [1,1,1,-15,16],  15773, -113, 43596572);

if(FAIL_COUNT > 0,
  printf("\nFATAL: %d failures detected!\n", FAIL_COUNT);
  error("provenance verification failed");
);
print("\nALL PROVENANCE & INDEPENDENT PARI CHECKS PASSED (0 failures)!");
}
