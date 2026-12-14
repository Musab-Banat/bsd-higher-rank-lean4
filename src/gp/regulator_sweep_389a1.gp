/* ============================================================================
 * regulator_sweep_389a1.gp
 * ============================================================================
 * Sweeps all primes 5 <= p <= 500 on 389a1 (N = 389), classifying ordinary,
 * anomalous, and supersingular primes and checking normalized p-adic regulator
 * unit status (v_p(Reg_p) == 2).
 * ============================================================================ */
default(parisizemax, 512000000);
E = ellinit("389a1");
P1 = [-1, 1]; P2 = [0, 0];
{
  my(ss_list = List(), anom_list = List(), nonunit_reg = List(), ord_count = 0);
  forprime(p = 5, 500,
    if(p == 389, next);
    my(ap = ellap(E, p));
    if(ap == 0,
      listput(ss_list, p),
      ord_count++;
      if(Mod(ap, p) == 1, listput(anom_list, p));
      my(reg = ellpadicregulator(E, p, 3, [P1, P2]));
      my(v_exc = valuation(reg, p) - 2);
      if(v_exc != 0, listput(nonunit_reg, [p, v_exc]));
    )
  );
  printf("Sweep 5 <= p <= 500 on 389a1 (%d good ordinary primes):\n", ord_count);
  print("  Supersingular primes (a_p = 0): ", Vec(ss_list));
  print("  Anomalous primes (a_p = 1 mod p): ", Vec(anom_list));
  print("  Ordinary primes with v_p(Reg_p) != 2: ", Vec(nonunit_reg));
}
quit;
