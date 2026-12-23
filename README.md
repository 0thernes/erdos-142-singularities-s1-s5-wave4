# Wave-4 Pure-Kernel Formalization Across the Five Grand Singularities (`S1`–`S5`) of the Erdős Problem #142 Battlespace

- **Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`)
- **ORCID:** [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648)
- **Repository:** [`https://github.com/0thernes/erdos-142-singularities-s1-s5-wave4`](https://github.com/0thernes/erdos-142-singularities-s1-s5-wave4)
- **Toolchain:** Zero-Mathlib **Lean 4.36.0** (`autoImplicit = false`, `warningAsError = true`, `11` Lean files, `8,617` lines, `390` declarations / `278` theorems, `64/64` crown declarations strictly within `[propext, Classical.choice, Quot.sound]`, `lake env leanchecker --fresh Wave4Singularities` & `Solution` exit `0`)
- **Monograph:** [`dist/Donahue_2026_erdos142_singularities_s1_s5_wave4.pdf`](dist/Donahue_2026_erdos142_singularities_s1_s5_wave4.pdf) (10-page AMS-LaTeX, `0` warnings, `0.00 pt` overfull hboxes) · Clean-room arXiv bundle: [`dist/arxiv_submission.tar.gz`](dist/arxiv_submission.tar.gz)
- **License:** Code `Apache-2.0` · Monograph & Documentation `CC-BY-4.0`

> **Honest Epistemic Boundary:** **Erdős Problem #142 (\$10,000), the asymptotic forms of Singularities `S1`–`S5`, integer $r_k(N)$ asymptotics, Rankin's exponent $1/\lceil\log_2 k\rceil$, and exact odd-cycle Shannon capacities $\Theta(C_n)$ ($n \ge 7$) remain OPEN WORLDWIDE.** Every result claimed in this repository is an explicitly scoped machine-checked theorem, exact finite extremal, formal barrier certificate, or constructive witness bound. Cross-pillar implications in `GrandBridgeAndControls.lean` are explicitly marked `REDUCTION_ONLY`. Within Pillar `S1`, `c3_Z3_exact_eq_18` ($c_3(\mathbb{Z}/3\mathbb{Z}) = 18$) is included as a self-contained pure-kernel cross-check credited to `0TH-2026-085` (`0thernes/erdos-142-karam-z4-exponential-and-extremals`) and is not double-counted as a new result here. This preprint is **not peer reviewed**; AI-assisted proof engineering and verification under human direction are disclosed in `LIMITATIONS.md` and Section 8 of the monograph.

---

## Five Grand Singularities (`S1`–`S5`) Headline Summary

| Pillar | Module | Headline Machine-Checked Results |
|---|---|---|
| **Core** | `Wave4Singularities/Core.lean` | Exact integer Cauchy–Schwarz, weighted AM–GM, zero-log Gibbs inequality, constructive CRT polynomial root lifting, odd-prime & 2-adic quadratic Hensel lifting. |
| **S1** | `Wave4Singularities/S1CornersSquaresNOF.lean` | All-$n$ exponential $\square^3$ flat-box blindspot ($N^6$ vs. $\le N^5$, decay $\le 2^{-n/2}$) via pure-integer Walsh–Parseval (**0 axioms** on `box3_product_coupled_eq_one`); 3-party NOF discrepancy lower bound; all-$n \ge 1$ 3D corners $3 c_3(\mathbb{F}_3^n) \le 2 \cdot 27^n$ (cross-checking $c_3(\mathbb{Z}/3\mathbb{Z})=18$ from `0TH-2026-085`); all-$n$ axis-aligned squares $4\,\mathrm{sq}_2(\mathbb{F}_2^n) \le 3 \cdot 4^n$ (exact $3, 12$ at $n=1,2$); exact cyclic squares $\mathrm{sq}_2(\mathbb{Z}/N\mathbb{Z}) = 3, 6, 10, 16$ ($N=2..5$). |
| **S2** | `Wave4Singularities/S2EntropicPFRBoundary.lean` | Zero-log Shannon subadditivity & strong subadditivity; **zero-log non-abelian finite-group GGMT entropic Ruzsa triangle inequality** (valid for *every* finite group $G$ without commutativity) + exact subgroup zero-distance; sharp integer additive energy $3E(A) \le 2|A|^3+|A|$ (attained by every AP); universal $\mathbb{Z}$-boundary Shannon entropy leakage $(3k^2)^{k^2} N \le (2k^3+k)^{k^2}$ & uniform $4^{k^2} N \le (3k)^{k^2}$ ($\ge \log_2(4/3) \approx 0.41504$ bits $\forall k \ge 2$); constructive Ruzsa Covering Lemma on $\mathbb{Z}$. |
| **S3** | `Wave4Singularities/S3MultiPolySzemeredi.lean` | Universal mod-8 refutation of the Berend–Bilu false friend $(y^2-2)(y^2-3)(y^2-6) \equiv 4,6 \pmod 8$; constructive proof that $Q(y) = (y^2-13)(y^2-17)(y^2-221)$ has zero rational roots yet possesses a root modulo *every* $m \ge 1$; all-odd-prime quadratic Sárközy $|A|^2 \le p$; 4-term PET `{0,y,2y,y²}` over $\mathbb{F}_p$ ($p \ge 5$); exact `{0,y,y²}` ($p=3..23$, witness $29$); exact `{0,y,2y,y³}` ($p=5..17$, witness $19$); quintic Sárközy exact ($p=11,31,41$), witnesses ($61,71$), and the 20-pt resonance spike at $p=101 \equiv 1 \pmod{25}$. |
| **S4** | `Wave4Singularities/S4CubicInverseStep4BCH.lean` | All-prime $p \ge 5$ symmetric trilinear integration; exact characteristic-3 classical cubic integrability iff $3 \mid c_{iii}$ ($\forall n \ge 1$); Tao–Ziegler non-classical $\mathbb{Z}/9\mathbb{Z}$ cubic phase $\varphi(x)=2(x \bmod 3)$; global Freiman 2-homomorphism affineness (`[propext, Quot.sound]`) & alternating $\det_3$ integration obstruction over $\mathbb{F}_p^3$; **zero-division 20-variable Step-4 BCH identity on $\mathrm{UT}_5(\mathbb{Z})$** (`scale = 1,327,104`) with nontrivial step-4 bracket `[Y',[X',[X',Y']]]_{0,4} = 2` (**0 axioms**). |
| **S5** | `Wave4Singularities/S5Erdos142Stage1AndShannon.lean` | Exact all-odd-$N$ $\mathrm{LP}_1 = \mathrm{Local}_2 = 2N/3$ and lifted Sherali–Adams $\mathrm{SA}_2 = 4N/7$ ($N \ge 5$, yielding $7 r_3(\mathbb{Z}/N\mathbb{Z}) \le 4N$, strict gap $3 < 4$ at $N=7$); exact Lasserre Level-1 Schur form $49 \cdot \mathbf{1}^\top(Y - xx^\top)\mathbf{1} = 2N(7-N) < 0$ for *every* $N \ge 8$ (exact threshold $N=7$); all-$p \ge 1$ Kelley–Meka $L^p$ boost & 4-factor log-loss collapse; $p$-adic valuation sphere $k$-AP refutation; carry-coupled gains ($M=4,5,6$); and **seven new $D=8$ odd-cycle Shannon capacity records** ($C_{63}, C_{65}, C_{67}, C_{69}, C_{73}, C_{77}, C_{81}$). |
| **Bridge & Palomar** | `Wave4Singularities/GrandBridgeAndControls.lean`, `Challenge.lean`, `Solution.lean` | Three `REDUCTION_ONLY` cross-pillar couplings (`S1→S4`, `S2→S5`, `S3→S5`), concrete non-vacuity & adversarial boundary control suite (`finGroupZ3`, $N=7$ vs $N=8$ Lasserre transition, `{0,1,3}` witness), and Palomar `Challenge.lean` / zero-`sorry` `Solution.lean`. |

---

## Independent Clean-Room Verification

```bash
sha256sum -c CHECKSUMS.sha256
lake build
lake env lean -DwarningAsError=true VerifyAxioms.lean
lake env leanchecker --fresh Wave4Singularities
lake env leanchecker --fresh Solution
python3 scripts/verify_wave4_s1_s5.py --with-lean
```

See [`CLAIMS.md`](CLAIMS.md), [`STATEMENT_FIDELITY.md`](STATEMENT_FIDELITY.md), [`LIMITATIONS.md`](LIMITATIONS.md), and [`REPLICATION.md`](REPLICATION.md) for the full claims register, fidelity audit, limitations, and replication details.

---

## Verbatim Axiom Audit (`VerifyAxioms.lean`)

Output of `lake env lean -DwarningAsError=true VerifyAxioms.lean` (identical to [`audit_artifacts/verify_axioms_output.txt`](audit_artifacts/verify_axioms_output.txt); all `64/64` crown declarations strictly within `[propext, Classical.choice, Quot.sound]`):

```text
'Wave4Singularities.Core.int_cauchy_schwarz' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave4Singularities.Core.nat_weighted_am_gm_list' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave4Singularities.Core.zero_log_gibbs_inequality' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave4Singularities.Core.crt_poly_root' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave4Singularities.Core.hensel_lift_odd_prime_quad' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave4Singularities.Core.hensel_lift_two_adic_quad' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave4Singularities.S1.box3_product_coupled_eq_one' does not depend on any axioms
'Wave4Singularities.S1.box3_flat_box_exponential_blindspot_all_n' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave4Singularities.S1.nof_discrepancy_communication_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave4Singularities.S1.c3_Z3_exact_eq_18' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave4Singularities.S1.c3_f3_all_n_ge_1_two_thirds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave4Singularities.S1.sq2_f2_universal_three_quarters_all_n' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave4Singularities.S1.sq2_f2_exact_n1_and_n2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave4Singularities.S1.sq2_Z5_upper_16' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave4Singularities.S1.sq2_cyclic_exact_N2_to_N5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave4Singularities.S2.zero_log_shannon_subadditivity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave4Singularities.S2.zero_log_strong_subadditivity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave4Singularities.S2.FinGroup.ggmt_entropic_ruzsa_triangle_zero_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave4Singularities.S2.FinGroup.subgroup_zero_entropic_ruzsa_distance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave4Singularities.S2.exact_max_additive_energy_Z' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave4Singularities.S2.ap_attains_max_additive_energy_Z' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave4Singularities.S2.z_boundary_shannon_entropy_leakage_all_sets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave4Singularities.S2.ruzsa_covering_lemma_Z' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave4Singularities.S3.berend_bilu_mod8_refutation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave4Singularities.S3.odd_prime_qr_structure' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave4Singularities.S3.all_modulus_rootless_intersective_Q' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave4Singularities.S3.quadratic_sarkozy_sqrt_bound_all_primes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave4Singularities.S3.four_term_poly_pet_control_fp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave4Singularities.S3.multi_poly_quad_extremals_fp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave4Singularities.S3.multi_poly_cubic4_2026_frontier_fp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave4Singularities.S3.quintic_sarkozy_extremals_and_p101_resonance' depends on axioms: [propext]
'Wave4Singularities.S4.symmetric_trilinear_integration_all_p_ge_5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave4Singularities.S4.char3_classical_cubic_integrability_iff_zero_diag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave4Singularities.S4.tao_ziegler_nonclassical_cubic_phase_mod9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave4Singularities.S4.freiman_2hom_is_affine_mod' depends on axioms: [propext, Quot.sound]
'Wave4Singularities.S4.freiman_trihom_alternating_det_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave4Singularities.S4.UT5.exp24_mul_eq_Z24' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave4Singularities.S4.UT5.step4_bch_ut5_exact_integer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave4Singularities.S4.UT5.malcev_coord_step4_nontrivial_witness' does not depend on any axioms
'Wave4Singularities.S5.lp1_and_local2_exact_two_thirds_all_odd_N' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave4Singularities.S5.sa2_lifted_exact_four_sevenths_all_odd_N' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave4Singularities.S5.r3_cyclic_four_sevenths_all_odd_N' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave4Singularities.S5.lasserre_psd_refutes_sa2_all_N_ge_8' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave4Singularities.S5.kelley_meka_holder_lp_moment_boost_all_p' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave4Singularities.S5.km_four_factor_log_loss_collapse_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave4Singularities.S5.padic_valuation_sphere_contains_all_kAPs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave4Singularities.S5.carry_coupled_strict_gain_witnesses' depends on axioms: [propext]
'Wave4Singularities.S5.c63_shannon_d8_record' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave4Singularities.S5.c65_shannon_d8_record' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave4Singularities.S5.c67_shannon_d8_record' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave4Singularities.S5.c69_shannon_d8_record' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave4Singularities.S5.c73_shannon_d8_record' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave4Singularities.S5.c77_shannon_d8_record' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave4Singularities.S5.c81_shannon_d8_record' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave4Singularities.S5.wave4_seven_shannon_d8_records_c63_to_c81' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave4Singularities.Bridge.reduction_only_s1_s4_box_to_u4_separation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave4Singularities.Bridge.reduction_only_s2_s5_entropy_leakage_meets_lp_boost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave4Singularities.Bridge.reduction_only_s3_s5_intersectivity_and_padic_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave4Singularities.Bridge.non_vacuity_and_adversarial_boundary_controls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PalomarSolution.solution_s1_corners_squares_and_flat_box' depends on axioms: [propext, Classical.choice, Quot.sound]
'PalomarSolution.solution_s2_ggmt_and_z_boundary_leakage' depends on axioms: [propext, Classical.choice, Quot.sound]
'PalomarSolution.solution_s3_intersectivity_and_sarkozy' depends on axioms: [propext, Classical.choice, Quot.sound]
'PalomarSolution.solution_s4_cubic_inverse_and_step4_bch' depends on axioms: [propext, Classical.choice, Quot.sound]
'PalomarSolution.solution_s5_sa2_lasserre_and_shannon_c63_to_c81' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
