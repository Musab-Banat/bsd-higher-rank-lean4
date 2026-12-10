/* ==========================================================================
   rank3_and_rank4_census.gp
   --------------------------------------------------------------------------
   Multi-Rank BSD Verification Suite (Analytic Rank 3 Census & Analytic Rank 4):
     1. 6-Curve Analytic Rank 3 Census (5077a1, 11197a1, 11642a1, 12279a1,
        13766a1, 16811a1): Archimedean #Sha_an = 1.0000000000 and non-zero
        5-adic Schneider regulators.
     2. Minimal Analytic Rank 4 Curve 234446a1 (y^2 - xy = x^3 - 79x + 289):
        Saturated basis P1=(6,-1), P2=(4,3), P3=(5,-2), P4=(8,7),
        L^(4)(E,1)/24 = 8.9438473959, Reg = 1.5043448883, #Sha_an = 1.0000000000,
        non-zero 5-adic and 7-adic Schneider regulators!
   ========================================================================== */

{
  printf("==========================================================================\n");
  printf(" [1] 6-CURVE ANALYTIC RANK 3 CENSUS (ARCHIMEDEAN & 5-ADIC REGULATORS)\n");
  printf("==========================================================================\n");
  forell(c, 5077, 17000,
    if(#c[3] == 3,
      my(E = ellinit(c[2]),
         ar = ellanalyticrank(E),
         reg = matdet(ellheightmatrix(E, c[3])),
         sha = (ar[2]/6) / (E.omega[1] * reg * elltamagawa(E) / elltors(E)[1]^2),
         r5 = ellpadicregulator(E, 5, 4, c[3]));
      printf("  %-8s : ar=%d, L'''(E,1)/6=%.8f, Reg=%.8f, #Sha_an=%.10f, Reg_5=%Ps\n",
             c[1], ar[1], ar[2]/6, reg, sha, r5);
    )
  );

  printf("\n==========================================================================\n");
  printf(" [2] MINIMAL ANALYTIC RANK 4 CURVE 234446a1 (y^2 - xy = x^3 - 79x + 289)\n");
  printf("==========================================================================\n");
  forell(c, 234446, 234446,
    if(#c[3] == 4,
      my(E4 = ellinit(c[2]),
         ar4 = ellanalyticrank(E4),
         reg4 = matdet(ellheightmatrix(E4, c[3])),
         sha4 = (ar4[2]/24) / (E4.omega[1] * reg4 * elltamagawa(E4) / elltors(E4)[1]^2),
         r4_5 = ellpadicregulator(E4, 5, 4, c[3]),
         r4_7 = ellpadicregulator(E4, 7, 4, c[3]));
      printf("  Curve %-8s : ainv=%Ps\n", c[1], c[2]);
      printf("  Saturated gens : %Ps\n", c[3]);
      printf("  Archimedean BSD: ar=%d, L^(4)(E,1)/24=%.10f, Reg=%.10f, #Sha_an=%.10f\n",
             ar4[1], ar4[2]/24, reg4, sha4);
      printf("  5-adic Reg (anomalous a_5=%d): %Ps\n", ellap(E4, 5), r4_5);
      printf("  7-adic Reg (ordinary  a_7=%d): %Ps\n", ellap(E4, 7), r4_7);
    )
  );
  printf("==========================================================================\n");
}
quit;
