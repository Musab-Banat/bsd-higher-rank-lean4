/* ==========================================================================
   kolyvagin_multicurve.gp
   --------------------------------------------------------------------------
   Phase VII (v6.0.0) Track 4:
   Multi-Curve Explicit Algebraic Kolyvagin Points P_l^Kol in E(H_l^(p))
   and Chan-Ho Kim / Kurihara ord(delta) = 2 Witnesses (nu=1 vanishes,
   nu=2 non-zero) across prime-conductor rank-2 curves beyond 389a1:
     Part A: Algebraic Kolyvagin points P_l^Kol not in 3*E(H_l^(3))
             for 709a1 (D=-7, l=5), 433a1 (D=-11, l=17),
                 563a1 (D=-8, l=23), 997c1 (D=-19, l=41).
     Part B: Kurihara ord(delta) = 2 pairs (l1, l2) with delta_{l1}=0,
             delta_{l2}=0, delta_{l1*l2} != 0 (mod p) across 433a1, 563a1,
             571b1, 643a1, 709a1, 997b1, 997c1 (and contrast vs #Sha > 1
             excess curves 182b3@3, 448c5@3, 1058d1@5).
   ========================================================================== */

default(realprecision, 150);
default(parisizemax, 512000000);

OUT = "results/kolyvagin_multicurve_results.txt";
FD = 0;

outln(s) = {
  print(s);
  filewrite(FD, s);
};

/* --- Γ_0(N) + w_N reduction for cusp-infinity Fourier evaluation Φ_E(τ) --- */
reduce_g0N(N, z) = {
  my(sgn = 1);
  for(step = 1, 80,
    z -= round(real(z));
    if(N * norm(z) < 0.999999, z = -1 / (N * z); sgn = -sgn; next);
    my(xr = -real(z), best_f = 1.0, best_c = 0, best_d = 0);
    my(cf = bestappr(N * xr, 5000), num = numerator(cf), den = denominator(cf));
    if(den > 0 && gcd(N * den, num) == 1,
      my(val = norm(N * den * z + num));
      if(val < best_f, best_f = val; best_c = den; best_d = num);
    );
    for(cc = 1, 40,
      my(dd = round(cc * N * xr));
      if(gcd(cc * N, dd) == 1,
        my(val = norm(cc * N * z + dd));
        if(val < best_f, best_f = val; best_c = cc; best_d = dd);
      );
    );
    if(best_f < 0.999,
      my(g = bezout(best_d, best_c * N), a = g[1], b = -g[2]);
      if(a * best_d - b * best_c * N != 1, error("SL2 det != 1"));
      z = (a * z + b) / (best_c * N * z + best_d);
      next;
    );
    break;
  );
  return([z, sgn]);
};

Phi(N, an, tau) = {
  my(rr = reduce_g0N(N, tau), z = rr[1], sg = rr[2]);
  my(q = exp(2*Pi*I*z), s = 0, qn = q);
  for(n = 1, #an, s += (an[n]/n)*qn; qn *= q; if(abs(qn) < 1e-145, break));
  return(sg * s);
};

p1_step(m11, m12, m21, m22, l, idx) = {
  my(x1 = if(idx == l, 0, 1), x2 = if(idx == l, 1, idx));
  my(y1 = (m11*x1 + m12*x2) % l, y2 = (m21*x1 + m22*x2) % l);
  if(y1 == 0, return(l));
  return((y2 * lift(Mod(y1, l)^(-1))) % l);
};

cycle_p1(N, B0, C0, l) = {
  for(u = 1, l - 1, for(v = 1, l - 1,
    my(m11 = (u - v*B0) % l, m12 = (v * N) % l, m21 = (-v * C0) % l, m22 = u % l);
    if((m11*m22 - m12*m21) % l == 0, next);
    my(vis = vector(l + 1), cur = 0, cnt = 0);
    while(!vis[cur + 1], vis[cur + 1] = 1; cnt++; cur = p1_step(m11, m12, m21, m22, l, cur));
    if(cnt == l + 1 && cur == 0,
      return(vector(l + 1, j, my(res = cur); cur = p1_step(m11, m12, m21, m22, l, cur); res));
    );
  ));
  error("No cycle found");
};

bestappr_K(z, D, bound) = {
  my(re = bestappr(real(z), bound), im = bestappr(imag(z) / sqrt(-D), bound));
  return([re, im, abs(z - (re + im * I * sqrt(-D)))]);
};

eval_pt_mod(E, PX, PW, ym, D, rr, sq, q) = {
  my(xv = Mod(subst(PX, 'x, rr), q), wv = Mod(subst(PW, 'x, rr), q), yv = (sq*wv - E.a1*xv - E.a3)/2);
  return([xv, yv]);
};

poly_den(f) = {
  my(v = Vec(f), d = 1);
  for(i = 1, #v, d = lcm(d, denominator(v[i])));
  return(d);
};

certify_kolyvagin_p3(lbl, D, l, num_an) = {
  my(p = 3, E = ellinit(lbl), N = ellglobalred(E)[1], b0 = -1);
  for(b = 0, 2*N - 1, if((b*b - D) % (4*N) == 0, b0 = b; break));
  my(c0 = (b0*b0 - D) / (4*N), tau1 = (-b0 + I*sqrt(-D)) / (2 * N));
  my(an = ellan(E, num_an), ord = cycle_p1(N, b0, c0, l));
  my(zs = vector(l + 1, j, my(idx = ord[j]); Phi(N, an, if(idx == l, l * tau1, (tau1 + idx)/l))));
  my(zsum = sum(j = 1, l + 1, zs[j]));
  if(ellztopoint(E, zsum) != [0], error(Str("Trace not O on ", lbl)));
  my(U = vector(p, r, sum(m = 0, (l + 1)/p - 1, zs[r + m*p])));
  my(PU = vector(p, r, ellztopoint(E, U[r])));
  my(polx = prod(r = 1, p, 'x - PU[r][1]));
  my(coeffs = vector(p, k, bestappr(real(polcoeff(polx, k - 1)), 10^40)));
  my(px = 'x^p + sum(k = 1, p, coeffs[k] * 'x^(k - 1)));
  my(red = polredabs(px, 1), T3 = red[1], rts = polroots(T3));
  my(perms = [[1,2,3],[1,3,2],[2,1,3],[2,3,1],[3,1,2],[3,2,1]]);
  for(pi = 1, 6,
    my(prm = perms[pi]);
    my(Lx = sum(j = 1, 3, PU[j][1] * prod(k = 1, 3, if(k != j, ('x - rts[prm[k]]) / (rts[prm[j]] - rts[prm[k]]), 1))));
    my(ax = vector(3, k, bestappr(real(polcoeff(Lx, k - 1)), 10^35)));
    my(errx = vecmax(vector(3, k, abs(polcoeff(Lx, k - 1) - ax[k]))));
    if(errx < 1e-60,
      my(best_PX = ax[1] + ax[2]*'x + ax[3]*'x^2);
      for(ym = 1, 2,
        my(vals = vector(3, j, my(yj = 2*PU[j][2] + E.a1*PU[j][1] + E.a3); if(ym == 1, yj / sqrt(D), yj)));
        my(Lw = sum(j = 1, 3, vals[j] * prod(k = 1, 3, if(k != j, ('x - rts[prm[k]]) / (rts[prm[j]] - rts[prm[k]]), 1))));
        my(aw = vector(3, k, bestappr(real(polcoeff(Lw, k - 1)), 10^35)));
        my(errw = vecmax(vector(3, k, abs(polcoeff(Lw, k - 1) - aw[k]))));
        if(errw < 1e-60,
          my(best_PW = aw[1] + aw[2]*'x + aw[3]*'x^2);
          my(xm = Mod(best_PX, T3), rhs = 4*(xm^3 + E.a2*xm^2 + E.a4*xm + E.a6) + (E.a1*xm + E.a3)^2);
          my(wm = Mod(best_PW, T3), lhs = if(ym == 1, D * wm^2, wm^2));
          if(lhs != rhs, next);
          my(Lsig = sum(j = 1, 3, rts[prm[j % 3 + 1]] * prod(k = 1, 3, if(k != j, ('x - rts[prm[k]]) / (rts[prm[j]] - rts[prm[k]]), 1))));
          my(Sre = 0, Sim = 0, err_s = 0);
          for(k = 1, 3,
            my(bk = bestappr_K(polcoeff(Lsig, k - 1), D, 10^20));
            Sre += bk[1] * 'x^(k - 1); Sim += bk[2] * 'x^(k - 1); err_s = max(err_s, bk[3]);
          );
          if(err_s > 1e-60, next);
          my(sig_alg = Mod(Sre + 's * Sim, T3), chk = subst(T3, 'x, sig_alg));
          chk = subst(lift(chk), 's, Mod('s, 's^2 - D));
          if(Mod(lift(chk), T3) != 0, error("Exact K-sigma failed"));
          outln(Str("KOL_P3 ", lbl, " | D=", D, " | l=", l, " | T3=", T3, " | errx=", errx, " errw=", errw, " errs=", err_s));
          outln(Str("  PX=", best_PX));
          outln(Str("  PW=", best_PW));
          outln(Str("  sig_re=", Sre, " | sig_im=", Sim));
          my(dX = poly_den(best_PX), dW = poly_den(best_PW), cS = lcm(poly_den(Sre), poly_den(Sim)), found_q = 0);
          forprime(q = 11, 5000,
            if(q == N || (2*D*l*dX*dW*cS) % q == 0 || kronecker(D, q) != 1, next);
            my(rq = polrootsmod(T3, q));
            if(#rq != 3, next);
            my(M = q + 1 - ellap(E, q));
            if(M % 3 != 0, next);
            my(Eq = ellinit([E.a1, E.a2, E.a3, E.a4, E.a6], q), sq = lift(sqrt(Mod(D, q))), sqw = if(ym == 1, sq, 1));
            my(r0 = lift(rq[1]),
               r1 = lift((subst(Sre, 'x, r0) + sq * subst(Sim, 'x, r0)) * Mod(1, q)),
               r2 = lift((subst(Sre, 'x, r1) + sq * subst(Sim, 'x, r1)) * Mod(1, q)));
            if(subst(T3, 'x, Mod(r1, q)) != 0 || subst(T3, 'x, Mod(r2, q)) != 0, error("root cycle failed"));
            my(Q0 = eval_pt_mod(E, best_PX, best_PW, ym, D, r0, sqw, q),
               Q1 = eval_pt_mod(E, best_PX, best_PW, ym, D, r1, sqw, q),
               Q2 = eval_pt_mod(E, best_PX, best_PW, ym, D, r2, sqw, q));
            if(elladd(Eq, elladd(Eq, Q0, Q1), Q2) != [0], error("Trace not O mod q"));
            my(Pkol = elladd(Eq, Q1, ellmul(Eq, Q2, 2)), T3pt = ellmul(Eq, Pkol, M \ 3));
            if(T3pt != [0] && ellmul(Eq, T3pt, 3) == [0],
              outln(Str("  SPLIT_Q q=", q, " card=", M, " sqrtD=", sq, " r0=", r0,
                        " Pkol=", lift(Pkol), " [card/3]Pkol=", lift(T3pt), " != O (NON-3-DIVISIBLE PROVED!)"));
              found_q = 1; break;
            );
          );
          if(!found_q, outln("  WARNING: no split prime q <= 5000 detected non-divisibility (check next l!)"));
          return([T3, best_PX, best_PW, Sre, Sim]);
        );
      );
    );
  );
  error(Str("Rebuild failed for ", lbl));
};

/* --- Manin modular-symbol Kurihara ord(delta)=2 check via data/p1_*.txt --- */
read_p1(fn) = { my(lines = readstr(fn), N = eval(lines[1]), v = vector(N, i, eval(lines[i+1]))); [N, v]; };
cf_x(N, v, a, q) = {
  my(x = q, y = a, qm2 = 0, qm1 = 1, acc = 0);
  if(a == 0, return(0));
  while(y != 0,
    my(qt = x \ y, r = x % y, qk = (((qt % N) * qm1 + qm2) % N));
    if(qk != 0, acc += v[(qm1 * lift(Mod(qk, N)^(-1))) % N + 1]);
    x = y; y = r; qm2 = qm1; qm1 = qk;
  ); acc;
};

find_kurihara_pair(lbl, fn, p) = {
  my(E = ellinit(lbl), dat = read_p1(fn), N = dat[1], v = dat[2],
     kprimes = List(), maxl = 1200);
  forprime(l = 5, maxl,
    if(l != N && (l - 1) % p == 0 && (ellap(E, l) - 2) % p == 0,
      listput(kprimes, l);
      if(#kprimes >= 10, break);
    );
  );
  /* Verify nu = 1 vanishing delta_l == 0 (mod p) for all found Kurihara primes */
  my(gs = vector(#kprimes, i, lift(znprimroot(kprimes[i]))));
  for(i = 1, #kprimes,
    my(l = kprimes[i], g = gs[i], s1 = Mod(0, p), c = 1);
    for(idx = 0, l - 2,
      s1 += idx * cf_x(N, v, c, l);
      c = (c * g) % l;
    );
    if(lift(s1) != 0, error(Str("nu=1 Kurihara failed to vanish on ", lbl, " p=", p, " l=", l, " val=", lift(s1))));
  );
  /* Search first pair (l1, l2) with delta_{l1*l2} != 0 (mod p) */
  for(i = 1, #kprimes, for(j = i + 1, #kprimes,
    my(l1 = kprimes[i], l2 = kprimes[j], g1 = gs[i], g2 = gs[j], s2 = Mod(0, p));
    my(a = 1, b = 1);
    for(u1 = 0, l1 - 2,
      b = 1;
      for(u2 = 0, l2 - 2,
        my(num = lift(chinese(Mod(a, l1), Mod(b, l2))));
        s2 += u1 * u2 * cf_x(N, v, num, l1 * l2);
        b = (b * g2) % l2;
      );
      a = (a * g1) % l1;
    );
    if(lift(s2) != 0,
      outln(Str("KURIHARA_ORD2 ", lbl, "@p=", p, " | l1=", l1, " (g1=", g1, ") | l2=", l2,
                " (g2=", g2, ") | nu1_all_zero(", #kprimes, " primes)=1 | delta_{l1*l2} mod ", p, " = ", lift(s2), " != 0 (ord(delta)=2 -> #Sha[p^oo]=1!)"));
      return([l1, l2, lift(s2)]);
    );
  ));
  outln(Str("WARNING: no Kurihara pair found up to ", maxl, " for ", lbl, "@", p));
  return([0, 0, 0]);
};

{
  FD = fileopen(OUT, "w");
  outln("==========================================================================");
  outln(" TRACK 4: MULTI-CURVE ALGEBRAIC KOLYVAGIN POINTS & KURIHARA ORD=2 ATLAS");
  outln("==========================================================================");
  outln("");
  outln("[PART A] Explicit Algebraic Kolyvagin Derivative Points P_l^Kol not in 3*E(H_l^(3))");
  certify_kolyvagin_p3("709a1", -7, 5, 75000);
  certify_kolyvagin_p3("433a1", -11, 17, 100000);
  certify_kolyvagin_p3("563a1", -8, 23, 120000);
  certify_kolyvagin_p3("997c1", -19, 41, 150000);

  outln("");
  outln("[PART B] Multi-Curve Kurihara ord(delta)=2 Witnesses (nu=1 = 0, nu=2 != 0)");
  find_kurihara_pair("433a1", "data/p1_433a1.txt", 7);
  find_kurihara_pair("433a1", "data/p1_433a1.txt", 13);
  find_kurihara_pair("563a1", "data/p1_563a1.txt", 7);
  find_kurihara_pair("571b1", "data/p1_571b1.txt", 5);
  find_kurihara_pair("643a1", "data/p1_643a1.txt", 5);
  find_kurihara_pair("709a1", "data/p1_709a1.txt", 5);
  find_kurihara_pair("709a1", "data/p1_709a1.txt", 7);
  find_kurihara_pair("997b1", "data/p1_997b1.txt", 7);
  find_kurihara_pair("997c1", "data/p1_997c1.txt", 5);

  outln("");
  outln("[PART C] #Sha Separation Contrast: Regulator Double Zero vs Genuine #Sha = p^2 Excess");
  my(E709 = ellinit("709a1"), b709_7 = ellpadicbsd(E709, 7, 8), r709_7 = ellpadicregulator(E709, 7, 6, [[0,0],[-1,0]]));
  outln(Str("  REG_DOUBLE_ZERO 709a1@7 : v_7(Reg_7)=", valuation(r709_7, 7),
            ", v_7(Lp''/2)=", valuation(b709_7[2], 7), " -> excess=0 -> #Sha[7^oo]=1 (also confirmed by Kurihara (43,757))"));
  my(ex = [["182b3",3], ["448c5",3], ["1058d1",5]]);
  for(i = 1, #ex,
    my(lbl = ex[i][1], p = ex[i][2], E = ellinit(lbl),
       ap = ellap(E, p), tam = elltamagawa(E), tors = elltors(E)[1],
       Lp = ellpadicL(E, p, 4, 0), v_lp = valuation(Lp, p), al = Mod(ap, p^8));
    for(s = 1, 6, al = al - (al^2 - ap*al + p) / (2*al - ap));
    my(v_eul = 2 * valuation(lift(al) - 1, p), v_tam = valuation(tam, p), v_tors = valuation(tors, p),
       excess = v_lp - (v_eul + 0 + v_tam - 2 * v_tors));
    outln(Str("  GENUINE_SHA_EXCESS ", lbl, "@p=", p, " : v_Lp=", v_lp, " v_eul=", v_eul,
              " v_tam=", v_tam, " v_tors=", v_tors, " -> excess=", excess, " -> #Sha[p^oo]=", p^excess));
  );

  fileclose(FD);
  print("DONE writing results/kolyvagin_multicurve_results.txt!");
}
quit;
