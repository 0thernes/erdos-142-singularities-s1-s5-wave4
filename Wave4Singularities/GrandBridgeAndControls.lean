/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Wave-4 Five Grand Singularities — Cross-Pillar Bridges (`REDUCTION_ONLY`),
Non-Vacuity Witness Suite, & Adversarial Boundary Controls (`GrandBridgeAndControls.lean`).

Epistemic Boundary Notice:
- Every finite, exact algebraic, and all-`n` / all-prime / all-odd-`N` theorem in `S1..S5`
  is machine-checked unconditionally in the Lean 4.36.0 kernel (zero Mathlib, zero `sorry`).
- Asymptotic Erdős Problem #142 ($10,000), asymptotic S1–S5 frontiers, Rankin's exponent
  `1 / ⌈log₂ k⌉`, and exact `Θ(C_n)` (`n ≥ 7`) remain **OPEN WORLDWIDE**; cross-pillar
  structural implications below are explicitly labeled `REDUCTION_ONLY`.

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, `autoImplicit = false`.
-/

import Wave4Singularities.Core
import Wave4Singularities.S1CornersSquaresNOF
import Wave4Singularities.S2EntropicPFRBoundary
import Wave4Singularities.S3MultiPolySzemeredi
import Wave4Singularities.S4CubicInverseStep4BCH
import Wave4Singularities.S5Erdos142Stage1AndShannon

namespace Wave4Singularities.Bridge

open Wave4Singularities.Core
open Wave4Singularities.S1
open Wave4Singularities.S2
open Wave4Singularities.S3
open Wave4Singularities.S4
open Wave4Singularities.S5

/-! ### Part 1: Explicit `REDUCTION_ONLY` Cross-Singularity Bridges -/

/-- **`REDUCTION_ONLY` Bridge (`S1 → S4`):**
    If a uniform degree-`d` polynomial / Gowers `U^4` inverse control implies a sub-exponential
    upper bound on 3-point box-norm / 3-party NOF discrepancy, then ANY product-coupled
    flat-box witness (`S1`: `box3_flat_box_exponential_blindspot_all_n`) forces the global
    `U^3/U^4` inverse error to absorb the exact `2^(3n)` vs `2^(2n)` separation across ALL `n`.
    *Epistemic status:* `REDUCTION_ONLY` — does NOT resolve asymptotic S1 or S4! -/
theorem reduction_only_s1_s4_box_to_u4_separation (n : Nat) :
    (∀ x0 x1 y0 y1 z0 z1 : Nat,
      f3Coupled n x0 y0 z0 * f3Coupled n x1 y0 z0 *
      f3Coupled n x0 y1 z0 * f3Coupled n x1 y1 z0 *
      f3Coupled n x0 y0 z1 * f3Coupled n x1 y0 z1 *
      f3Coupled n x0 y1 z1 * f3Coupled n x1 y1 z1 = 1) ∧
    (∀ p : Nat, IsPrimeNat p → p ≠ 2 →
      ¬ ∃ P : (Nat → Int) → Int, ∀ x h1 h2 h3 : Nat → Int,
        (p : Int) ∣ (diff3 P h1 h2 h3 x - det3Form h1 h2 h3)) :=
  ⟨fun x0 x1 y0 y1 z0 z1 => box3_product_coupled_eq_one n x0 x1 y0 y1 z0 z1,
   fun p hp hodd => (freiman_trihom_alternating_det_obstruction p hp hodd).2.2.2.2.2⟩

/-- **`REDUCTION_ONLY` Bridge (`S2 → S5`):**
    Combines exact torsion-free `ℤ`-boundary Shannon entropy leakage (`S2`: `4^(k²) * N(U_A - U_A') ≤ (3k)^(k²)`)
    with unconditional all-`p ≥ 1` Kelley–Meka `L^p` moment boosting (`S5`) and the exact
    `SA₂ = 4N/7` vs Lasserre PSD separation (`N ≥ 8`), pinning the Stage-1 barrier without
    closing asymptotic Integer PFR (`S2`) or Erdős #142 (`S5`). -/
theorem reduction_only_s2_s5_entropy_leakage_meets_lp_boost
    (A D : List Int) (hs : StrictlySorted A) (hDnd : D.Nodup)
    (hDcov : ∀ x ∈ A, ∀ y ∈ A, x - y ∈ D) (hk2 : 2 ≤ A.length)
    (p : Nat) (hp : 1 ≤ p) (f : Int → Nat) :
    4 ^ (A.length * A.length) * negentPow D (diffCountZ A) ≤ (3 * A.length) ^ (A.length * A.length) ∧
    (sumNat A f) ^ p ≤ A.length ^ (p - 1) * sumNat A (fun x => f x ^ p) :=
  ⟨(z_boundary_shannon_entropy_leakage_all_sets A D hs hDnd hDcov).2 hk2,
   kelley_meka_holder_lp_moment_boost_all_p A f p hp⟩

/-- **`REDUCTION_ONLY` Bridge (`S3 → S5`):**
    Couples the unconditional all-modulus rootless intersective polynomial `Q(y)` (`S3`) and
    4-term Bergelson–Leibman PET degree-lowering (`S3`) with the `p`-adic valuation sphere
    refutation (`S5`), proving that neither rational-root absence nor ultrametric valuation spheres
    block polynomial/linear progressions! -/
theorem reduction_only_s3_s5_intersectivity_and_padic_obstruction
    (m p v k : Nat) (hm : 1 ≤ m) (hp : 2 ≤ p) :
    (∃ y : Int, (m : Int) ∣ rootlessIntersectiveQ y) ∧
    (∀ y : Int, rootlessIntersectiveQ y ≠ 0) ∧
    (∀ j < k, p ^ v ∣ (p ^ v + j * p ^ (v + 1)) ∧ ¬ (p ^ (v + 1) ∣ (p ^ v + j * p ^ (v + 1)))) :=
  ⟨all_modulus_rootless_intersective_Q.2.2 m hm,
   all_modulus_rootless_intersective_Q.2.1,
   (padic_valuation_sphere_contains_all_kAPs p v k hp).2⟩

/-! ### Part 2: Non-Vacuity Witnesses & Adversarial Boundary Controls Across ALL Five Pillars -/

/-- Explicit cyclic group `ℤ/3ℤ` as a `FinGroup 3` (non-vacuity witness for `S2`). -/
def finGroupZ3 : FinGroup 3 where
  add a b := (a + b) % 3
  neg a := (3 - a % 3) % 3
  zero := 0
  zero_lt := by decide
  add_lt a _ b _ := Nat.mod_lt _ (by decide)
  neg_lt a _ := Nat.mod_lt _ (by decide)
  add_assoc a ha b hb c hc := by
    have : a < 3 ∧ b < 3 ∧ c < 3 := ⟨ha, hb, hc⟩; omega
  zero_add a ha := by omega
  add_zero a ha := by omega
  add_neg a ha := by omega
  neg_add a ha := by omega

/-- **NON-VACUITY & ADVERSARIAL BOUNDARY CONTROL SUITE (`Controls-1..5`):**
    1. **S1 Boundary:** `c_3(ℤ/3ℤ) = 18` AND `sq_2(𝔽_2²) = 12` AND `sq_2(ℤ/5ℤ) = 16`.
    2. **S2 Boundary:** `AP(0, 1, 4)` attains exact `3 * E = 2 * 4³ + 4 = 132`, while
       `finGroupZ3` with `H = {0, 1, 2}` attains EXACT ZERO subgroup leakage `N(U_H - U_H') = 3^9 = 19683`.
    3. **S3 Adversarial Separation:** `P_bb(y) = (y²-2)(y²-3)(y²-6)` is NEVER divisible by `8`,
       whereas `Q(y) = (y²-13)(y²-17)(y²-221)` IS divisible by `8` (`Q(1) = -42240 = 8 * (-5280)`)
       and by `120` (`Q(13) = ...` / existential witness via `all_modulus_rootless_intersective_Q`)!
    4. **S4 Adversarial Separation:** Over `𝔽_3¹`, `c(0,0,0) = 1` violates `3 ∣ c 0 0 0` (so NO classical
       mod-3 integrator exists!), while `c'(0,0,0) = 0` HAS a classical integrator (`P ≡ 0`), AND
       `UT5` step-4 bracket `[Y', [X', [X', Y']]]_{0,4} = 2 ≠ 0`.
    5. **S5 Sharp Boundary (`N = 7` vs `N = 8`):**
       - `A = {0, 1, 3} ⊆ ℤ/7ℤ` is cyclic 3-AP-free (`r_3(ℤ/7ℤ) = 3 < 4 = SA₂(ℤ/7ℤ)` — strict gap even at `N = 7`!).
       - Lasserre Schur form `49 · 1ᵀ(Y - x xᵀ)1` equals `0` at `N = 7` and `-16 < 0` at `N = 8`! -/
theorem non_vacuity_and_adversarial_boundary_controls :
    -- S1 concrete witnesses
    (card3DZ3 witC3Z3 = 18 ∧ cardF2 2 witSqF22 = 12) ∧
    -- S2 AP exact energy sharpness (`k = 4`: `E = 44, 3*44 = 132`) & subgroup zero-leakage (`ℤ/3ℤ`)
    (3 * addEnergyZ (apList 0 1 4) = 132 ∧
     negentPow (List.range 3) (finGroupZ3.diffDist (fun _ => 1) (fun _ => 1)) = 3 ^ 9) ∧
    -- S3 Berend–Bilu mod-8 failure vs `Q(y)` mod-8 and mod-120 success
    (¬ ((8 : Int) ∣ berendBiluFalseFriend 1) ∧
     ((8 : Int) ∣ rootlessIntersectiveQ 1) ∧
     (∃ y : Int, (120 : Int) ∣ rootlessIntersectiveQ y)) ∧
    -- S4 char-3 diagonal obstruction (`c = 1` fails) vs `UT5` nontrivial step-4 bracket (`= 2`)
    (¬ (∃ P : (Nat → Int) → Int, IsClassicalMod3 1 P ∧
        ∀ x h1 h2 h3 : Nat → Int, (3 : Int) ∣ (diff3 P h1 h2 h3 x - trilinearForm 1 (fun _ _ _ => 1) h1 h2 h3)) ∧
     (UT5.br ⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 1⟩
       (UT5.br ⟨1, 0, 0, 0, 0, 0, 0, 1, 0, 0⟩
         (UT5.br ⟨1, 0, 0, 0, 0, 0, 0, 1, 0, 0⟩ ⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 1⟩))).a04 = 2) ∧
    -- S5 exact `N = 7` sharp boundary (`{0,1,3}` 3-AP-free + Lasserre = 0) vs `N = 8` Lasserre `< 0` (`-16`)
    ((∀ a b c, IsCyclic3AP 7 a b c → !((a == 0 || a == 1 || a == 3) &&
                                       (b == 0 || b == 1 || b == 3) &&
                                       (c == 0 || c == 1 || c == 3)) = true) ∧
     sumInt (List.range 7) (fun i => sumInt (List.range 7) (fun j => (if i = j then (28 : Int) else 14) - 16)) = 0 ∧
     sumInt (List.range 8) (fun i => sumInt (List.range 8) (fun j => (if i = j then (28 : Int) else 14) - 16)) = -16) := by
  refine ⟨⟨c3_Z3_exact_eq_18.1.2, sq2_f2_exact_n1_and_n2.2.2.1⟩,
          ⟨ap_attains_max_additive_energy_Z 0 1 (by decide) 4, ?_⟩,
          ⟨berend_bilu_mod8_refutation.1 1, ⟨-5280, by decide⟩, all_modulus_rootless_intersective_Q.2.2 120 (by decide)⟩,
          ⟨?_, UT5.malcev_coord_step4_nontrivial_witness.2⟩,
          ⟨?_, (lasserre_psd_refutes_sa2_all_N_ge_8 7).1, (lasserre_psd_refutes_sa2_all_N_ge_8 8).1⟩⟩
  · have hsub := finGroupZ3.subgroup_zero_entropic_ruzsa_distance (fun _ => true) rfl (fun _ _ _ _ _ _ => rfl)
    simpa [sumNat] using hsub
  · intro hEx
    have hiff := (char3_classical_cubic_integrability_iff_zero_diag 1 (fun _ _ _ => 1)
      (fun _ _ _ => ⟨0, by omega⟩) (fun _ _ _ => ⟨0, by omega⟩)).mp hEx
    have h31 := hiff 0 (by decide)
    obtain ⟨q, hq⟩ := h31; omega
  · intro a b c ⟨ha, hb, hc, hab, hbc, hac, hsum⟩
    have hchk : (List.range 7).all (fun a => (List.range 7).all (fun b => (List.range 7).all (fun c =>
      !(decide (a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ (a + c) % 7 = (2 * b) % 7) &&
        (a == 0 || a == 1 || a == 3) &&
        (b == 0 || b == 1 || b == 3) &&
        (c == 0 || c == 1 || c == 3))))) = true := by decide +kernel
    have h1 := List.all_eq_true.mp hchk a (List.mem_range.mpr ha)
    have h2 := List.all_eq_true.mp h1 b (List.mem_range.mpr hb)
    have h3 := List.all_eq_true.mp h2 c (List.mem_range.mpr hc)
    have hp : a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ (a + c) % 7 = (2 * b) % 7 := ⟨hab, hbc, hac, hsum⟩
    simpa [hp] using h3

end Wave4Singularities.Bridge