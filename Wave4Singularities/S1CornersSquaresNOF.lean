/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Wave-4 Five Grand Singularities — Pillar S1 (`S1CornersSquaresNOF.lean`):
1. Exact `□³` Flat-Box Exponential Blindspot Theorem (unconditional ∀ n ≥ 0):
   For `f_n(x, y, z) = (-1)^(x·y ⊕ y·z ⊕ z·x)` on `(𝔽₂ⁿ)³`,
   `‖f_n‖_{□³}⁸ = 1` identically, yet for EVERY bounded flat product `u(x) v(y) w(z)`
   (`u², v², w² ≤ 1`), `(∑ u(x) v(y) w(z) f_n(x,y,z))² ≤ (2^n)^5` (normalized `≤ 2^(-n/2)`),
   proved via pure-integer Walsh–Parseval & Cauchy–Schwarz (zero floats, zero Mathlib).
2. Universal Multi-Party NOF Cylinder-Intersection Discrepancy-to-Communication Lower Bound.
3. Pure-Kernel Exact 3D Corners `c₃(ℤ/3ℤ) = 18` (algebraic 18-pt witness + 9-case layer theorem)
   and Unconditional All-`n ≥ 1` 3D Corners Ceiling `3 · c₃(𝔽₃ⁿ) ≤ 2 · 27ⁿ` (strictly beating 3/4).
4. First Fleet Formalization of Axis-Aligned Squares `sq₂(G)`:
   - Universal monotonicity `c₂ ≤ sq₂`
   - Universal all-`n ≥ 1` bound `4 · sq₂(𝔽₂ⁿ) ≤ 3 · 4ⁿ` (sharp at `n = 1, 2`)
   - Pure-kernel exact `sq₂(𝔽₂¹) = 3`, `sq₂(𝔽₂²) = 12`, `sq₂(ℤ/2ℤ) = 3`,
     `sq₂(ℤ/3ℤ) = 6`, `sq₂(ℤ/4ℤ) = 10`, and `sq₂(ℤ/5ℤ) = 16` (strict separations vs `c₂`).

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, `autoImplicit = false`.
-/

import Wave4Singularities.Core

namespace Wave4Singularities.S1

open Wave4Singularities.Core

/-! ### Part 1: Exact `□³` Flat-Box Exponential Blindspot (`∀ n`, Pure-Integer Walsh–Parseval) -/

/-- Exact mod-2 inner product on `n`-bit vectors represented as natural numbers `< 2^n`. -/
def f2Dot : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | k + 1, x, y => xor (decide (x % 2 = 1) && decide (y % 2 = 1)) (f2Dot k (x / 2) (y / 2))

/-- Exact bitwise XOR on `n`-bit vectors. -/
def xorN : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, x, y => (if (x % 2 != y % 2) then 1 else 0) + 2 * xorN k (x / 2) (y / 2)

theorem xorN_lt (n x y : Nat) : xorN n x y < 2 ^ n := by
  induction n generalizing x y with
  | zero => simp [xorN]
  | succ k ih =>
    simp only [xorN]
    have h := ih (x / 2) (y / 2)
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hp]; split <;> omega

theorem xorN_comm (n x y : Nat) : xorN n x y = xorN n y x := by
  induction n generalizing x y with
  | zero => rfl
  | succ k ih =>
    simp only [xorN, ih (x / 2) (y / 2)]
    have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
    have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
    rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;> simp [h1, h2]

theorem xorN_self (n x : Nat) : xorN n x x = 0 := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih => simp [xorN, ih (x / 2)]

theorem f2Dot_xor_left (n x y z : Nat) :
    f2Dot n (xorN n x y) z = xor (f2Dot n x z) (f2Dot n y z) := by
  induction n generalizing x y z with
  | zero => rfl
  | succ k ih =>
    simp only [xorN, f2Dot]
    have hmod : ((if (x % 2 != y % 2) then 1 else 0) + 2 * xorN k (x / 2) (y / 2)) % 2 =
                if (x % 2 != y % 2) then 1 else 0 := by split <;> omega
    have hdiv : ((if (x % 2 != y % 2) then 1 else 0) + 2 * xorN k (x / 2) (y / 2)) / 2 =
                xorN k (x / 2) (y / 2) := by split <;> omega
    simp only [hmod, hdiv, ih (x / 2) (y / 2) (z / 2)]
    have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
    have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
    have hz : z % 2 = 0 ∨ z % 2 = 1 := by omega
    rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;> rcases hz with h3 | h3 <;>
      simp [h1, h2, h3] <;> cases f2Dot k (x / 2) (z / 2) <;> cases f2Dot k (y / 2) (z / 2) <;> decide

theorem f2Dot_comm (n x y : Nat) : f2Dot n x y = f2Dot n y x := by
  induction n generalizing x y with
  | zero => rfl
  | succ k ih =>
    simp only [f2Dot, ih (x / 2) (y / 2), Bool.and_comm]

def f2Sign (b : Bool) : Int := if b then -1 else 1

theorem f2Sign_xor (a b : Bool) : f2Sign (xor a b) = f2Sign a * f2Sign b := by
  cases a <;> cases b <;> decide

theorem f2Sign_sq (b : Bool) : f2Sign b * f2Sign b = 1 := by
  cases b <;> decide

/-- The coupled 3-party / trilinear function `f_n(x, y, z) = (-1)^(x·y ⊕ y·z ⊕ z·x)` on `(𝔽₂ⁿ)³`. -/
def f3Coupled (n x y z : Nat) : Int :=
  f2Sign (xor (xor (f2Dot n x y) (f2Dot n y z)) (f2Dot n z x))

/-- **EXACT `□³` MAXIMALITY (`∀ n`):** Every 8-corner 3D box product of `f3Coupled n` equals `+1`
    identically! Therefore the degree-3 Gowers box norm achieves its absolute maximum `‖f_n‖_{□³}⁸ = 1`. -/
theorem box3_product_coupled_eq_one (n x0 x1 y0 y1 z0 z1 : Nat) :
    f3Coupled n x0 y0 z0 * f3Coupled n x1 y0 z0 *
    f3Coupled n x0 y1 z0 * f3Coupled n x1 y1 z0 *
    f3Coupled n x0 y0 z1 * f3Coupled n x1 y0 z1 *
    f3Coupled n x0 y1 z1 * f3Coupled n x1 y1 z1 = 1 := by
  unfold f3Coupled
  simp only [f2Sign_xor]
  generalize f2Dot n x0 y0 = a00; generalize f2Dot n x1 y0 = a10
  generalize f2Dot n x0 y1 = a01; generalize f2Dot n x1 y1 = a11
  generalize f2Dot n y0 z0 = b00; generalize f2Dot n y1 z0 = b10
  generalize f2Dot n y0 z1 = b01; generalize f2Dot n y1 z1 = b11
  generalize f2Dot n z0 x0 = c00; generalize f2Dot n z0 x1 = c01
  generalize f2Dot n z1 x0 = c10; generalize f2Dot n z1 x1 = c11
  cases a00 <;> cases a10 <;> cases a01 <;> cases a11 <;>
    cases b00 <;> cases b10 <;> cases b01 <;> cases b11 <;>
    cases c00 <;> cases c01 <;> cases c10 <;> cases c11 <;> rfl

/-- Exact Walsh transform of `w : Nat → Int` on `𝔽₂ⁿ`. -/
def walshHat (n : Nat) (w : Nat → Int) (t : Nat) : Int :=
  sumInt (List.range (2 ^ n)) (fun z => w z * f2Sign (f2Dot n t z))

theorem sumInt_range_double (M : Nat) (g : Nat → Int) :
    sumInt (List.range (2 * M)) g =
    sumInt (List.range M) (fun m => g (2 * m) + g (2 * m + 1)) := by
  induction M with
  | zero => simp [sumInt_nil]
  | succ k ih =>
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h1, List.range_succ, List.range_succ, sumInt_append, sumInt_append,
        sumInt_cons, sumInt_nil, sumInt_cons, sumInt_nil, Int.add_zero, Int.add_zero, ih]
    rw [List.range_succ, sumInt_append, sumInt_cons, sumInt_nil, Int.add_zero]
    omega

/-- **EXACT PURE-INTEGER WALSH–PARSEVAL IDENTITY (`∀ n ≥ 0`):**
    `∑_{t < 2^n} (walshHat n w t)² = 2^n * ∑_{z < 2^n} (w z)²`. -/
theorem walsh_parseval_exact (n : Nat) (w : Nat → Int) :
    sumInt (List.range (2 ^ n)) (fun t => walshHat n w t * walshHat n w t) =
    ((2 ^ n : Nat) : Int) * sumInt (List.range (2 ^ n)) (fun z => w z * w z) := by
  induction n generalizing w with
  | zero =>
    unfold walshHat
    simp only [Nat.pow_zero, List.range_one, sumInt_cons, sumInt_nil, Int.add_zero,
               f2Dot, f2Sign, Bool.false_eq_true, ↓reduceIte, Int.mul_one, Int.natCast_one, Int.one_mul]
  | succ k ih =>
    let w0 : Nat → Int := fun m => w (2 * m)
    let w1 : Nat → Int := fun m => w (2 * m + 1)
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hhat_ev : ∀ r : Nat, walshHat (k + 1) w (2 * r) = walshHat k w0 r + walshHat k w1 r := by
      intro r
      unfold walshHat
      rw [hp, sumInt_range_double]
      have hcongr : sumInt (List.range (2 ^ k)) (fun m =>
          w (2 * m) * f2Sign (f2Dot (k + 1) (2 * r) (2 * m)) +
          w (2 * m + 1) * f2Sign (f2Dot (k + 1) (2 * r) (2 * m + 1))) =
          sumInt (List.range (2 ^ k)) (fun m =>
            w0 m * f2Sign (f2Dot k r m) + w1 m * f2Sign (f2Dot k r m)) := by
        refine sumInt_congr _ _ _ (fun m _ => ?_)
        have hdot0 : f2Dot (k + 1) (2 * r) (2 * m) = f2Dot k r m := by
          simp only [f2Dot]
          have h1 : (2 * r) % 2 = 0 := by omega
          have h2 : (2 * r) / 2 = r := by omega
          have h3 : (2 * m) / 2 = m := by omega
          simp [h1, h2, h3]
        have hdot1 : f2Dot (k + 1) (2 * r) (2 * m + 1) = f2Dot k r m := by
          simp only [f2Dot]
          have h1 : (2 * r) % 2 = 0 := by omega
          have h2 : (2 * r) / 2 = r := by omega
          have h3 : (2 * m + 1) / 2 = m := by omega
          simp [h1, h2, h3]
        rw [hdot0, hdot1]
      rw [hcongr, sumInt_add]
    have hhat_od : ∀ r : Nat, walshHat (k + 1) w (2 * r + 1) = walshHat k w0 r - walshHat k w1 r := by
      intro r
      unfold walshHat
      rw [hp, sumInt_range_double]
      have hcongr : sumInt (List.range (2 ^ k)) (fun m =>
          w (2 * m) * f2Sign (f2Dot (k + 1) (2 * r + 1) (2 * m)) +
          w (2 * m + 1) * f2Sign (f2Dot (k + 1) (2 * r + 1) (2 * m + 1))) =
          sumInt (List.range (2 ^ k)) (fun m =>
            w0 m * f2Sign (f2Dot k r m) - w1 m * f2Sign (f2Dot k r m)) := by
        refine sumInt_congr _ _ _ (fun m _ => ?_)
        have hdot0 : f2Dot (k + 1) (2 * r + 1) (2 * m) = f2Dot k r m := by
          simp only [f2Dot]
          have h1 : (2 * m) % 2 = 0 := by omega
          have h2 : (2 * r + 1) / 2 = r := by omega
          have h3 : (2 * m) / 2 = m := by omega
          simp [h1, h2, h3]
        have hdot1 : f2Dot (k + 1) (2 * r + 1) (2 * m + 1) = xor true (f2Dot k r m) := by
          simp only [f2Dot]
          have h1 : (2 * r + 1) % 2 = 1 := by omega
          have h2 : (2 * m + 1) % 2 = 1 := by omega
          have h3 : (2 * r + 1) / 2 = r := by omega
          have h4 : (2 * m + 1) / 2 = m := by omega
          simp [h1, h2, h3, h4]
        rw [hdot0, hdot1, f2Sign_xor]
        have hst : f2Sign true = -1 := rfl
        rw [hst]; dsimp only [w0, w1]; grind
      rw [hcongr, sumInt_sub]
    rw [hp, sumInt_range_double, sumInt_range_double]
    have hpar : sumInt (List.range (2 ^ k)) (fun r =>
        walshHat (k + 1) w (2 * r) * walshHat (k + 1) w (2 * r) +
        walshHat (k + 1) w (2 * r + 1) * walshHat (k + 1) w (2 * r + 1)) =
        sumInt (List.range (2 ^ k)) (fun r =>
          2 * (walshHat k w0 r * walshHat k w0 r + walshHat k w1 r * walshHat k w1 r)) := by
      refine sumInt_congr _ _ _ (fun r _ => ?_)
      rw [hhat_ev r, hhat_od r]; grind
    rw [hpar, sumInt_mul_left, sumInt_add, ih w0, ih w1, sumInt_add]
    rw [Int.natCast_mul]; grind

/-- Exact bijection invariance of `sumInt (List.range (2^n))` under XOR translation `y ↦ xorN n x y`. -/
theorem sumInt_xor_bijection (n x : Nat) (g : Nat → Int) :
    sumInt (List.range (2 ^ n)) (fun y => g (xorN n x y)) =
    sumInt (List.range (2 ^ n)) g := by
  induction n generalizing x g with
  | zero =>
    simp only [Nat.pow_zero, List.range_one, sumInt_cons, sumInt_nil, Int.add_zero, xorN]
  | succ k ih =>
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hp, sumInt_range_double, sumInt_range_double]
    by_cases hx : x % 2 = 0
    · have hstep : sumInt (List.range (2 ^ k)) (fun m =>
          g (xorN (k + 1) x (2 * m)) + g (xorN (k + 1) x (2 * m + 1))) =
          sumInt (List.range (2 ^ k)) (fun m =>
            g (2 * xorN k (x / 2) m) + g (2 * xorN k (x / 2) m + 1)) := by
        refine sumInt_congr _ _ _ (fun m _ => ?_)
        have he : xorN (k + 1) x (2 * m) = 2 * xorN k (x / 2) m := by
          simp only [xorN]
          have h1 : (2 * m) % 2 = 0 := by omega
          have h2 : (2 * m) / 2 = m := by omega
          simp [hx, h1, h2]
        have ho : xorN (k + 1) x (2 * m + 1) = 2 * xorN k (x / 2) m + 1 := by
          simp only [xorN]
          have h1 : (2 * m + 1) % 2 = 1 := by omega
          have h2 : (2 * m + 1) / 2 = m := by omega
          simp [hx, h1, h2]; omega
        rw [he, ho]
      rw [hstep]
      exact ih (x / 2) (fun m => g (2 * m) + g (2 * m + 1))
    · have hx1 : x % 2 = 1 := by omega
      have hstep : sumInt (List.range (2 ^ k)) (fun m =>
          g (xorN (k + 1) x (2 * m)) + g (xorN (k + 1) x (2 * m + 1))) =
          sumInt (List.range (2 ^ k)) (fun m =>
            g (2 * xorN k (x / 2) m + 1) + g (2 * xorN k (x / 2) m)) := by
        refine sumInt_congr _ _ _ (fun m _ => ?_)
        have he : xorN (k + 1) x (2 * m) = 2 * xorN k (x / 2) m + 1 := by
          simp only [xorN]
          have h1 : (2 * m) % 2 = 0 := by omega
          have h2 : (2 * m) / 2 = m := by omega
          simp [hx1, h1, h2]; omega
        have ho : xorN (k + 1) x (2 * m + 1) = 2 * xorN k (x / 2) m := by
          simp only [xorN]
          have h1 : (2 * m + 1) % 2 = 1 := by omega
          have h2 : (2 * m + 1) / 2 = m := by omega
          simp [hx1, h1, h2]
        rw [he, ho]
      rw [hstep]
      have hswap : sumInt (List.range (2 ^ k)) (fun m =>
            g (2 * xorN k (x / 2) m + 1) + g (2 * xorN k (x / 2) m)) =
          sumInt (List.range (2 ^ k)) (fun m =>
            g (2 * xorN k (x / 2) m) + g (2 * xorN k (x / 2) m + 1)) :=
        sumInt_congr _ _ _ (fun m _ => Int.add_comm _ _)
      rw [hswap]
      exact ih (x / 2) (fun m => g (2 * m) + g (2 * m + 1))

/-- **CROWN THEOREM (`S1-A`): EXACT `□³` FLAT-BOX EXPONENTIAL BLINDSPOT (`∀ n ≥ 0`):**
    The coupled function `f_n(x, y, z) = (-1)^(x·y ⊕ y·z ⊕ z·x)` has maximum box norm
    `‖f_n‖_{□³}⁸ = 1` identically, YET for EVERY bounded flat-box product `u(x) v(y) w(z)`
    (`u(x)², v(y)², w(z)² ≤ 1`), its squared correlation is at most `(2^n)^5` —
    meaning normalized flat-box correlation decays exponentially as `≤ 2^(-n/2)`! -/
theorem box3_flat_box_exponential_blindspot_all_n (n : Nat) (u v w : Nat → Int)
    (hu : ∀ x < 2 ^ n, u x * u x ≤ 1)
    (hv : ∀ y < 2 ^ n, v y * v y ≤ 1)
    (hw : ∀ z < 2 ^ n, w z * w z ≤ 1) :
    let corr := sumInt (List.range (2 ^ n)) (fun x =>
                  sumInt (List.range (2 ^ n)) (fun y =>
                    sumInt (List.range (2 ^ n)) (fun z =>
                      u x * v y * w z * f3Coupled n x y z)))
    corr * corr ≤ ((2 ^ n : Nat) : Int) ^ 5 := by
  have hinner : ∀ x y : Nat,
      sumInt (List.range (2 ^ n)) (fun z => u x * v y * w z * f3Coupled n x y z) =
      (u x * v y * f2Sign (f2Dot n x y)) * walshHat n w (xorN n x y) := by
    intro x y
    unfold walshHat
    rw [← sumInt_mul_left]
    refine sumInt_congr _ _ _ (fun z _ => ?_)
    unfold f3Coupled
    have hdot : xor (f2Dot n y z) (f2Dot n z x) = f2Dot n (xorN n x y) z := by
      rw [f2Dot_xor_left, f2Dot_comm n z x, Bool.xor_comm]
    have hassoc : xor (xor (f2Dot n x y) (f2Dot n y z)) (f2Dot n z x) =
                  xor (f2Dot n x y) (f2Dot n (xorN n x y) z) := by
      rw [Bool.xor_assoc, hdot]
    rw [hassoc, f2Sign_xor]; grind
  dsimp only
  have hrew : sumInt (List.range (2 ^ n)) (fun x =>
                sumInt (List.range (2 ^ n)) (fun y =>
                  sumInt (List.range (2 ^ n)) (fun z =>
                    u x * v y * w z * f3Coupled n x y z))) =
              sumInt (List.range (2 ^ n)) (fun x =>
                sumInt (List.range (2 ^ n)) (fun y =>
                  (u x * v y * f2Sign (f2Dot n x y)) * walshHat n w (xorN n x y))) :=
    sumInt_congr _ _ _ (fun x _ => sumInt_congr _ _ _ (fun y _ => hinner x y))
  rw [hrew]
  let g : Nat → Int := fun x =>
    sumInt (List.range (2 ^ n)) (fun y =>
      (u x * v y * f2Sign (f2Dot n x y)) * walshHat n w (xorN n x y))
  have hcs_x := int_cauchy_schwarz_ones (List.range (2 ^ n)) g
  rw [List.length_range] at hcs_x
  have hgx_ub : ∀ x ∈ List.range (2 ^ n),
      g x * g x ≤ ((2 ^ n : Nat) : Int) * (((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int)) := by
    intro x hx
    have hxlt : x < 2 ^ n := List.mem_range.mp hx
    have hcs_y := int_cauchy_schwarz (List.range (2 ^ n))
      (fun y => u x * v y * f2Sign (f2Dot n x y))
      (fun y => walshHat n w (xorN n x y))
    have hf1 : sumInt (List.range (2 ^ n)) (fun y =>
        (u x * v y * f2Sign (f2Dot n x y)) * (u x * v y * f2Sign (f2Dot n x y))) ≤
        ((2 ^ n : Nat) : Int) := by
      have hconst : ((2 ^ n : Nat) : Int) = sumInt (List.range (2 ^ n)) (fun _ => (1 : Int)) := by
        rw [sumInt_const, List.length_range]; simp
      rw [hconst]
      refine sumInt_le_sumInt _ _ _ (fun y hy => ?_)
      have hylt : y < 2 ^ n := List.mem_range.mp hy
      have hsq1 : (u x * v y * f2Sign (f2Dot n x y)) * (u x * v y * f2Sign (f2Dot n x y)) =
                  (u x * u x) * (v y * v y) * (f2Sign (f2Dot n x y) * f2Sign (f2Dot n x y)) := by grind
      rw [hsq1, f2Sign_sq, Int.mul_one]
      have hvx : 0 ≤ v y * v y := by
        rcases Int.le_total 0 (v y) with h | h
        · exact Int.mul_nonneg h h
        · have : 0 ≤ -v y := by omega
          have := Int.mul_nonneg this this
          have : (-v y) * (-v y) = v y * v y := by grind
          omega
      have hu1 := hu x hxlt
      have hv1 := hv y hylt
      have hprod : (u x * u x) * (v y * v y) ≤ 1 * 1 :=
        Int.mul_le_mul hu1 hv1 hvx (by decide)
      omega
    have hf2 : sumInt (List.range (2 ^ n)) (fun y =>
        walshHat n w (xorN n x y) * walshHat n w (xorN n x y)) ≤
        ((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) := by
      have hbij := sumInt_xor_bijection n x (fun t => walshHat n w t * walshHat n w t)
      rw [hbij, walsh_parseval_exact]
      have hwn : sumInt (List.range (2 ^ n)) (fun z => w z * w z) ≤ ((2 ^ n : Nat) : Int) := by
        have hconst : ((2 ^ n : Nat) : Int) = sumInt (List.range (2 ^ n)) (fun _ => (1 : Int)) := by
          rw [sumInt_const, List.length_range]; simp
        rw [hconst]
        exact sumInt_le_sumInt _ _ _ (fun z hz => hw z (List.mem_range.mp hz))
      exact Int.mul_le_mul_of_nonneg_left hwn (Int.natCast_nonneg _)
    have hf2_nn : 0 ≤ sumInt (List.range (2 ^ n)) (fun y =>
        walshHat n w (xorN n x y) * walshHat n w (xorN n x y)) := by
      refine sumInt_nonneg _ _ (fun y _ => ?_)
      rcases Int.le_total 0 (walshHat n w (xorN n x y)) with h | h
      · exact Int.mul_nonneg h h
      · have : 0 ≤ -walshHat n w (xorN n x y) := by omega
        have := Int.mul_nonneg this this
        have : (-walshHat n w (xorN n x y)) * (-walshHat n w (xorN n x y)) =
               walshHat n w (xorN n x y) * walshHat n w (xorN n x y) := by grind
        omega
    have hmul := Int.mul_le_mul hf1 hf2 hf2_nn (Int.natCast_nonneg _)
    exact Int.le_trans hcs_y hmul
  have hsum_ub : sumInt (List.range (2 ^ n)) (fun x => g x * g x) ≤
                 ((2 ^ n : Nat) : Int) * (((2 ^ n : Nat) : Int) * (((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int))) := by
    have hconst : sumInt (List.range (2 ^ n)) (fun _ =>
        ((2 ^ n : Nat) : Int) * (((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int))) =
        ((2 ^ n : Nat) : Int) * (((2 ^ n : Nat) : Int) * (((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int))) := by
      rw [sumInt_const, List.length_range]
    rw [← hconst]
    exact sumInt_le_sumInt _ _ _ hgx_ub
  have hfin := Int.le_trans hcs_x (Int.mul_le_mul_of_nonneg_left hsum_ub (Int.natCast_nonneg _))
  have hpow5 : ((2 ^ n : Nat) : Int) ^ 5 =
      ((2 ^ n : Nat) : Int) * (((2 ^ n : Nat) : Int) * (((2 ^ n : Nat) : Int) *
      (((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int)))) := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; grind
  rw [hpow5]
  exact hfin

/-! ### Part 2: Universal Multi-Party NOF Discrepancy-to-Communication Lower Bound -/

/-- **UNIVERSAL MULTI-PARTY NOF DISCREPANCY-TO-COMMUNICATION LOWER BOUND (`∀ c, D, f, proto`):** -/
theorem nof_discrepancy_communication_lb {α : Type} (D : List α) (f : α → Int)
    (c : Nat) (proto : α → Nat) (Δ : Int)
    (hproto : ∀ x ∈ D, proto x < 2 ^ c)
    (hdisc : ∀ r < 2 ^ c,
      sumInt (D.filter (fun x => decide (proto x = r))) f ≤ Δ ∧
      -Δ ≤ sumInt (D.filter (fun x => decide (proto x = r))) f) :
    sumInt D f ≤ ((2 ^ c : Nat) : Int) * Δ ∧ -(((2 ^ c : Nat) : Int) * Δ) ≤ sumInt D f := by
  have hpart : ∀ (L : List α), (∀ x ∈ L, proto x < 2 ^ c) →
      sumInt L f = sumInt (List.range (2 ^ c)) (fun r =>
        sumInt (L.filter (fun x => decide (proto x = r))) f) := by
    intro L hL
    induction L with
    | nil =>
      simp only [sumInt_nil, List.filter_nil]
      have h0 : sumInt (List.range (2 ^ c)) (fun _ => (0 : Int)) = 0 := by rw [sumInt_const]; simp
      exact h0.symm
    | cons x xs ih =>
      rw [sumInt_cons, ih (fun y hy => hL y (List.mem_cons_of_mem x hy))]
      have hxlt : proto x < 2 ^ c := hL x (List.mem_cons_self ..)
      have hstep : sumInt (List.range (2 ^ c)) (fun r =>
            sumInt ((x :: xs).filter (fun y => decide (proto y = r))) f) =
          sumInt (List.range (2 ^ c)) (fun r =>
            (if proto x = r then f x else 0) +
            sumInt (xs.filter (fun y => decide (proto y = r))) f) := by
        refine sumInt_congr _ _ _ (fun r _ => ?_)
        simp only [List.filter_cons]
        by_cases hpr : proto x = r
        · simp [hpr, sumInt_cons]
        · simp [hpr]
      rw [hstep, sumInt_add]
      have hkronecker : ∀ (M k : Nat), k < M →
          sumInt (List.range M) (fun r => if k = r then f x else 0) = f x := by
        intro M k hk
        induction M with
        | zero => omega
        | succ m ihm =>
          rw [List.range_succ, sumInt_append, sumInt_cons, sumInt_nil, Int.add_zero]
          by_cases hkm : k = m
          · subst hkm
            have h0 : sumInt (List.range k) (fun r => if k = r then f x else 0) = 0 := by
              have hc := sumInt_congr (List.range k) (fun r => if k = r then f x else 0) (fun _ => 0)
                (fun r hr => by have := List.mem_range.mp hr; simp [show k ≠ r by omega])
              rw [hc, sumInt_const]; simp
            rw [h0]; simp
          · have hlt : k < m := by omega
            rw [ihm hlt]; simp [hkm]
      rw [hkronecker (2 ^ c) (proto x) hxlt]
  rw [hpart D hproto]
  have hconst_hi : ((2 ^ c : Nat) : Int) * Δ = sumInt (List.range (2 ^ c)) (fun _ => Δ) := by
    rw [sumInt_const, List.length_range]
  have hconst_lo : -(((2 ^ c : Nat) : Int) * Δ) = sumInt (List.range (2 ^ c)) (fun _ => -Δ) := by
    rw [sumInt_const, List.length_range]; grind
  constructor
  · rw [hconst_hi]
    exact sumInt_le_sumInt _ _ _ (fun r hr => (hdisc r (List.mem_range.mp hr)).1)
  · rw [hconst_lo]
    exact sumInt_le_sumInt _ _ _ (fun r hr => (hdisc r (List.mem_range.mp hr)).2)

/-! ### Part 3: Pure-Kernel Exact 3D Corners `c₃(ℤ/3ℤ) = 18` & All-`n ≥ 1` `3 · c₃(𝔽₃ⁿ) ≤ 2 · 27ⁿ` -/

theorem sumNat_range3 (f : Nat → Nat) :
    sumNat (List.range 3) f = f 0 + f 1 + f 2 := by
  rw [show List.range 3 = [0, 1, 2] by decide, sumNat_cons, sumNat_cons, sumNat_cons, sumNat_nil]
  omega

theorem sumNat_range5 (f : Nat → Nat) :
    sumNat (List.range 5) f = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide,
      sumNat_cons, sumNat_cons, sumNat_cons, sumNat_cons, sumNat_cons, sumNat_nil]
  omega

theorem sumNat_range9 (f : Nat → Nat) :
    sumNat (List.range 9) f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [show List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide,
      sumNat_cons, sumNat_cons, sumNat_cons, sumNat_cons, sumNat_cons,
      sumNat_cons, sumNat_cons, sumNat_cons, sumNat_cons, sumNat_nil]
  omega

def Is3DCornerFreeZ3 (A : Nat → Nat → Nat → Bool) : Prop :=
  ∀ x < 3, ∀ y < 3, ∀ z < 3, ∀ d : Nat, 1 ≤ d → d < 3 →
    ¬ (A x y z = true ∧ A ((x + d) % 3) y z = true ∧
       A x ((y + d) % 3) z = true ∧ A x y ((z + d) % 3) = true)

def card3DZ3 (A : Nat → Nat → Nat → Bool) : Nat :=
  sumNat (List.range 3) (fun z =>
    sumNat (List.range 3) (fun x =>
      sumNat (List.range 3) (fun y => if A x y z then 1 else 0)))

/-- Clean algebraic 18-point 3D-corner-free witness in `(ℤ/3ℤ)³`: `A = {(x,y,z) : (x + 3 - y) % 3 ≠ 2}`. -/
def witC3Z3 (x y _z : Nat) : Bool := decide ((x + 3 - y) % 3 ≠ 2)

theorem witC3Z3_card : card3DZ3 witC3Z3 = 18 := by decide +kernel

def check3DCornerFreeZ3 (A : Nat → Nat → Nat → Bool) : Bool :=
  (List.range 3).all (fun x =>
    (List.range 3).all (fun y =>
      (List.range 3).all (fun z =>
        (List.range 2).all (fun d0 =>
          let d := d0 + 1
          !(A x y z && A ((x + d) % 3) y z && A x ((y + d) % 3) z && A x y ((z + d) % 3))))))

theorem is3DCornerFreeZ3_of_check {A : Nat → Nat → Nat → Bool}
    (h : check3DCornerFreeZ3 A = true) : Is3DCornerFreeZ3 A := by
  intro x hx y hy z hz d hd1 hd3 ⟨h1, h2, h3, h4⟩
  unfold check3DCornerFreeZ3 at h
  have h1' := List.all_eq_true.mp h x (List.mem_range.mpr hx)
  have h2' := List.all_eq_true.mp h1' y (List.mem_range.mpr hy)
  have h3' := List.all_eq_true.mp h2' z (List.mem_range.mpr hz)
  have h4' := List.all_eq_true.mp h3' (d - 1) (List.mem_range.mpr (by omega))
  have hd_eq : d - 1 + 1 = d := by omega
  dsimp only at h4'
  rw [hd_eq, h1, h2, h3, h4] at h4'
  cases h4'

theorem witC3Z3_corner_free : Is3DCornerFreeZ3 witC3Z3 :=
  is3DCornerFreeZ3_of_check (by decide +kernel)

/-- Encode a 9-bit mask of `(ℤ/3ℤ)²` from a `z`-layer `A · · z` via recursive bit packing. -/
def packBits (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => packBits P k + (if P k then 2 ^ k else 0)

theorem packBits_lt (P : Nat → Bool) (n : Nat) : packBits P n < 2 ^ n := by
  induction n with
  | zero => simp [packBits]
  | succ k ih =>
    simp only [packBits]
    have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [hp]; split <;> omega

theorem packBits_bit (P : Nat → Bool) (n i : Nat) (hi : i < n) :
    ((packBits P n / 2 ^ i) % 2 == 1) = P i := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [packBits]
    by_cases hik : i < k
    · have hdvd : 2 ^ i ∣ 2 ^ k := ⟨2 ^ (k - i), by rw [← Nat.pow_add, show i + (k - i) = k by omega]⟩
      have h2k : 2 ^ k / 2 ^ i = 2 * 2 ^ (k - i - 1) := by
        have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
        have hmul : 2 ^ k = 2 ^ i * (2 * 2 ^ (k - i - 1)) := by
          have : k = i + 1 + (k - i - 1) := by omega
          conv => lhs; rw [this, Nat.pow_add, Nat.pow_add, Nat.pow_one]
          grind
        rw [hmul, Nat.mul_div_cancel_left _ hpos]
      cases hPk : P k
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact ih hik
      · simp only [↓reduceIte]
        have hadd_div : (packBits P k + 2 ^ k) / 2 ^ i = packBits P k / 2 ^ i + 2 ^ k / 2 ^ i := by
          obtain ⟨q, hq⟩ := hdvd
          rw [hq, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
              Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
        rw [hadd_div, h2k, Nat.add_mul_mod_self_left]
        exact ih hik
    · have heq : i = k := by omega
      subst heq
      have hlt : packBits P i < 2 ^ i := packBits_lt P i
      cases hPi : P i
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [Nat.div_eq_of_lt hlt]; decide
      · simp only [↓reduceIte]
        have hdiv : (packBits P i + 2 ^ i) / 2 ^ i = 1 := by
          have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
          have : packBits P i + 2 ^ i = packBits P i + 1 * 2 ^ i := by omega
          rw [this, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt]
        rw [hdiv]; decide

def maskHasBit (m i : Nat) : Bool := (m / 2 ^ i) % 2 == 1

def layerMaskZ3 (A : Nat → Nat → Nat → Bool) (z : Nat) : Nat :=
  packBits (fun i => A (i / 3) (i % 3) z) 9

def maskPop9 (m : Nat) : Nat :=
  sumNat (List.range 9) (fun i => if maskHasBit m i then 1 else 0)

def forbMaskZ3 (m d : Nat) : Nat :=
  packBits (fun i =>
    let x := i / 3; let y := i % 3
    maskHasBit m (3 * x + y) &&
    maskHasBit m (3 * ((x + d) % 3) + y) &&
    maskHasBit m (3 * x + (y + d) % 3)) 9

def has3DCornerMasks (m0 m1 m2 : Nat) : Bool :=
  let getL := fun z => if z == 0 then m0 else if z == 1 then m1 else m2
  (List.range 3).any (fun z =>
    (List.range 3).any (fun x =>
      (List.range 3).any (fun y =>
        (List.range 2).any (fun d0 =>
          let d := d0 + 1
          maskHasBit (getL z) (3 * x + y) &&
          maskHasBit (getL z) (3 * ((x + d) % 3) + y) &&
          maskHasBit (getL z) (3 * x + (y + d) % 3) &&
          maskHasBit (getL ((z + d) % 3)) (3 * x + y)))))

def checkC3Z3LayerBound : Bool :=
  (List.range 512).all (fun m0 =>
    let s0 := maskPop9 m0
    if s0 < 7 then true
    else
      let f1 := forbMaskZ3 m0 1
      let f2 := forbMaskZ3 m0 2
      let rem1 := 511 - f1
      let rem2 := 511 - f2
      let ub := s0 + maskPop9 rem1 + maskPop9 rem2
      if ub ≤ 18 then true
      else ub == 19 && has3DCornerMasks m0 rem1 rem2)

theorem checkC3Z3LayerBound_true : checkC3Z3LayerBound = true := by decide +kernel

theorem layerMaskZ3_lt (A : Nat → Nat → Nat → Bool) (z : Nat) : layerMaskZ3 A z < 512 :=
  packBits_lt _ 9

theorem maskHasBit_layerMaskZ3 (A : Nat → Nat → Nat → Bool) (z x y : Nat) (hx : x < 3) (hy : y < 3) :
    maskHasBit (layerMaskZ3 A z) (3 * x + y) = A x y z := by
  unfold maskHasBit layerMaskZ3
  rw [packBits_bit _ 9 (3 * x + y) (by omega)]
  have h1 : (3 * x + y) / 3 = x := by omega
  have h2 : (3 * x + y) % 3 = y := by omega
  rw [h1, h2]

theorem maskPop9_layerMaskZ3 (A : Nat → Nat → Nat → Bool) (z : Nat) :
    maskPop9 (layerMaskZ3 A z) =
    sumNat (List.range 3) (fun x => sumNat (List.range 3) (fun y => if A x y z then 1 else 0)) := by
  unfold maskPop9
  rw [sumNat_range9, sumNat_range3, sumNat_range3, sumNat_range3, sumNat_range3]
  have h00 := maskHasBit_layerMaskZ3 A z 0 0 (by decide) (by decide)
  have h01 := maskHasBit_layerMaskZ3 A z 0 1 (by decide) (by decide)
  have h02 := maskHasBit_layerMaskZ3 A z 0 2 (by decide) (by decide)
  have h10 := maskHasBit_layerMaskZ3 A z 1 0 (by decide) (by decide)
  have h11 := maskHasBit_layerMaskZ3 A z 1 1 (by decide) (by decide)
  have h12 := maskHasBit_layerMaskZ3 A z 1 2 (by decide) (by decide)
  have h20 := maskHasBit_layerMaskZ3 A z 2 0 (by decide) (by decide)
  have h21 := maskHasBit_layerMaskZ3 A z 2 1 (by decide) (by decide)
  have h22 := maskHasBit_layerMaskZ3 A z 2 2 (by decide) (by decide)
  change (if maskHasBit (layerMaskZ3 A z) (3 * 0 + 0) then 1 else 0) +
         (if maskHasBit (layerMaskZ3 A z) (3 * 0 + 1) then 1 else 0) +
         (if maskHasBit (layerMaskZ3 A z) (3 * 0 + 2) then 1 else 0) +
         (if maskHasBit (layerMaskZ3 A z) (3 * 1 + 0) then 1 else 0) +
         (if maskHasBit (layerMaskZ3 A z) (3 * 1 + 1) then 1 else 0) +
         (if maskHasBit (layerMaskZ3 A z) (3 * 1 + 2) then 1 else 0) +
         (if maskHasBit (layerMaskZ3 A z) (3 * 2 + 0) then 1 else 0) +
         (if maskHasBit (layerMaskZ3 A z) (3 * 2 + 1) then 1 else 0) +
         (if maskHasBit (layerMaskZ3 A z) (3 * 2 + 2) then 1 else 0) = _
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]; omega

theorem maskHasBit_forbMaskZ3 (m d x y : Nat) (hx : x < 3) (hy : y < 3) :
    maskHasBit (forbMaskZ3 m d) (3 * x + y) =
    (maskHasBit m (3 * x + y) && maskHasBit m (3 * ((x + d) % 3) + y) &&
     maskHasBit m (3 * x + (y + d) % 3)) := by
  unfold maskHasBit forbMaskZ3
  rw [packBits_bit _ 9 (3 * x + y) (by omega)]
  have h1 : (3 * x + y) / 3 = x := by omega
  have h2 : (3 * x + y) % 3 = y := by omega
  simp only [h1, h2]; rfl

theorem forbMaskZ3_lt (m d : Nat) : forbMaskZ3 m d < 512 := packBits_lt _ 9

theorem maskHasBit_sub511 (f i : Nat) (hf : f < 512) (hi : i < 9) :
    maskHasBit (511 - f) i = !(maskHasBit f i) := by
  have hchk : (List.range 512).all (fun m =>
      (List.range 9).all (fun j => maskHasBit (511 - m) j == !(maskHasBit m j))) = true := by
    decide +kernel
  have h1 := List.all_eq_true.mp hchk f (List.mem_range.mpr hf)
  have h2 := List.all_eq_true.mp h1 i (List.mem_range.mpr hi)
  exact beq_iff_eq.mp h2

theorem maskPop9_le_of_sub (m1 m2 : Nat) (h1 : m1 < 512) (h2 : m2 < 512)
    (hsub : ∀ i < 9, maskHasBit m1 i = true → maskHasBit m2 i = true) :
    maskPop9 m1 ≤ maskPop9 m2 ∧ (maskPop9 m1 = maskPop9 m2 → m1 = m2) := by
  have hle : maskPop9 m1 ≤ maskPop9 m2 := by
    unfold maskPop9
    refine sumNat_le_sumNat _ _ _ (fun i hi => ?_)
    cases hma : maskHasBit m1 i
    · simp
    · simp [hsub i (List.mem_range.mp hi) hma]
  refine ⟨hle, fun heq => ?_⟩
  have hbit_eq : ∀ i < 9, maskHasBit m1 i = maskHasBit m2 i := by
    intro i hi
    cases hma : maskHasBit m1 i
    · cases hmb : maskHasBit m2 i
      · rfl
      · exfalso
        have hstrict : ∀ (L : List Nat), i ∈ L → L.Nodup →
            (∀ j ∈ L, (if maskHasBit m1 j then 1 else 0) ≤ (if maskHasBit m2 j then 1 else 0)) →
            sumNat L (fun j => if maskHasBit m1 j then 1 else 0) <
            sumNat L (fun j => if maskHasBit m2 j then 1 else 0) := by
          intro L hmem hnd hdom
          induction L with
          | nil => cases hmem
          | cons u t ih =>
            rw [sumNat_cons, sumNat_cons]
            rcases List.mem_cons.mp hmem with rfl | ht
            · have hrest := sumNat_le_sumNat t _ _ (fun j hj => hdom j (List.mem_cons_of_mem i hj))
              simp only [hma, hmb, Bool.false_eq_true, ↓reduceIte]; omega
            · have hhead := hdom u (List.mem_cons_self ..)
              have htail := ih ht (List.nodup_cons.mp hnd).2 (fun j hj => hdom j (List.mem_cons_of_mem u hj))
              omega
        have hlt := hstrict (List.range 9) (List.mem_range.mpr hi) List.nodup_range (fun j hj => by
          cases hmj : maskHasBit m1 j
          · simp
          · simp [hsub j (List.mem_range.mp hj) hmj])
        unfold maskPop9 at heq; omega
    · rw [hsub i hi hma]
  have hrecon_chk : (List.range 512).all (fun x =>
      x == packBits (maskHasBit x) 9) = true := by decide +kernel
  have hr1 : m1 = packBits (maskHasBit m1) 9 :=
    beq_iff_eq.mp (List.all_eq_true.mp hrecon_chk m1 (List.mem_range.mpr h1))
  have hr2 : m2 = packBits (maskHasBit m2) 9 :=
    beq_iff_eq.mp (List.all_eq_true.mp hrecon_chk m2 (List.mem_range.mpr h2))
  rw [hr1, hr2]
  have hpack_congr : ∀ k ≤ 9, packBits (maskHasBit m1) k = packBits (maskHasBit m2) k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ j ih =>
      simp only [packBits, ih (by omega), hbit_eq j (by omega)]
  exact hpack_congr 9 (Nat.le_refl 9)

/-- **CROWN THEOREM (`S1-C1`): EXACT PURE-KERNEL 3D CORNERS `c₃(ℤ/3ℤ) = 18`!** -/
theorem c3_Z3_exact_eq_18 :
    (Is3DCornerFreeZ3 witC3Z3 ∧ card3DZ3 witC3Z3 = 18) ∧
    (∀ A : Nat → Nat → Nat → Bool, Is3DCornerFreeZ3 A → card3DZ3 A ≤ 18) := by
  refine ⟨⟨witC3Z3_corner_free, witC3Z3_card⟩, fun A hcf => ?_⟩
  let s0 := maskPop9 (layerMaskZ3 A 0)
  let s1 := maskPop9 (layerMaskZ3 A 1)
  let s2 := maskPop9 (layerMaskZ3 A 2)
  have hcard : card3DZ3 A = s0 + s1 + s2 := by
    unfold card3DZ3
    rw [sumNat_range3]
    dsimp only [s0, s1, s2]
    rw [maskPop9_layerMaskZ3 A 0, maskPop9_layerMaskZ3 A 1, maskPop9_layerMaskZ3 A 2]
  by_cases hle : s0 ≤ 6 ∧ s1 ≤ 6 ∧ s2 ≤ 6
  · omega
  · have hshift : ∀ z0 < 3, 7 ≤ maskPop9 (layerMaskZ3 A z0) → card3DZ3 A ≤ 18 := by
      intro z0 hz0 hbig
      let B : Nat → Nat → Nat → Bool := fun x y z => A x y ((z + z0) % 3)
      have hBcf : Is3DCornerFreeZ3 B := by
        intro x hx y hy z hz d hd1 hd3 ⟨h1, h2, h3, h4⟩
        dsimp only [B] at h1 h2 h3 h4
        have hmod : ((z + d) % 3 + z0) % 3 = ((z + z0) % 3 + d) % 3 := by omega
        rw [hmod] at h4
        exact hcf x hx y hy ((z + z0) % 3) (by omega) d hd1 hd3 ⟨h1, h2, h3, h4⟩
      have hBcard : card3DZ3 B = card3DZ3 A := by
        have hz0_cases : z0 = 0 ∨ z0 = 1 ∨ z0 = 2 := by omega
        have hcb : card3DZ3 B = maskPop9 (layerMaskZ3 B 0) + maskPop9 (layerMaskZ3 B 1) + maskPop9 (layerMaskZ3 B 2) := by
          unfold card3DZ3; rw [sumNat_range3]
          rw [maskPop9_layerMaskZ3 B 0, maskPop9_layerMaskZ3 B 1, maskPop9_layerMaskZ3 B 2]
        have hlb : ∀ zz : Nat, layerMaskZ3 B zz = layerMaskZ3 A ((zz + z0) % 3) := fun _ => rfl
        rw [hcb, hcard, hlb 0, hlb 1, hlb 2]
        dsimp only [s0, s1, s2]
        rcases hz0_cases with rfl | rfl | rfl
        · simp only [show (0 + 0) % 3 = 0 by decide, show (1 + 0) % 3 = 1 by decide, show (2 + 0) % 3 = 2 by decide]
        · simp only [show (0 + 1) % 3 = 1 by decide, show (1 + 1) % 3 = 2 by decide, show (2 + 1) % 3 = 0 by decide]; omega
        · simp only [show (0 + 2) % 3 = 2 by decide, show (1 + 2) % 3 = 0 by decide, show (2 + 2) % 3 = 1 by decide]; omega
      rw [← hBcard]
      let m0 := layerMaskZ3 B 0
      let m1 := layerMaskZ3 B 1
      let m2 := layerMaskZ3 B 2
      have hm0_lt : m0 < 512 := layerMaskZ3_lt B 0
      have hm1_lt : m1 < 512 := layerMaskZ3_lt B 1
      have hm2_lt : m2 < 512 := layerMaskZ3_lt B 2
      have hm0_ge : 7 ≤ maskPop9 m0 := by
        have heq : m0 = layerMaskZ3 A z0 := by
          change layerMaskZ3 B 0 = layerMaskZ3 A z0
          unfold layerMaskZ3
          have hzmod : (0 + z0) % 3 = z0 := by omega
          have hfn : (fun i => B (i / 3) (i % 3) 0) = (fun i => A (i / 3) (i % 3) z0) := by
            funext i; dsimp only [B]; rw [hzmod]
          rw [hfn]
        rw [heq]; exact hbig
      let f1 := forbMaskZ3 m0 1
      let f2 := forbMaskZ3 m0 2
      let rem1 := 511 - f1
      let rem2 := 511 - f2
      have hsub1 : ∀ i < 9, maskHasBit m1 i = true → maskHasBit rem1 i = true := by
        intro i hi hm1i
        have hx : i / 3 < 3 := by omega
        have hy : i % 3 < 3 := by omega
        have hxy : 3 * (i / 3) + i % 3 = i := by omega
        rw [maskHasBit_sub511 f1 i (forbMaskZ3_lt m0 1) hi]
        cases hft : maskHasBit f1 i
        · rfl
        · exfalso
          rw [← hxy, maskHasBit_forbMaskZ3 m0 1 (i / 3) (i % 3) hx hy] at hft
          simp only [Bool.and_eq_true] at hft
          have hb0 := maskHasBit_layerMaskZ3 B 0 (i / 3) (i % 3) hx hy
          have hb1 := maskHasBit_layerMaskZ3 B 0 ((i / 3 + 1) % 3) (i % 3) (by omega) hy
          have hb2 := maskHasBit_layerMaskZ3 B 0 (i / 3) ((i % 3 + 1) % 3) hx (by omega)
          have hb3 := maskHasBit_layerMaskZ3 B 1 (i / 3) (i % 3) hx hy
          rw [hxy] at hb3
          exact hBcf (i / 3) hx (i % 3) hy 0 (by decide) 1 (by decide) (by decide)
            ⟨hb0.symm.trans hft.1.1, hb1.symm.trans hft.1.2, hb2.symm.trans hft.2, hb3.symm.trans hm1i⟩
      have hsub2 : ∀ i < 9, maskHasBit m2 i = true → maskHasBit rem2 i = true := by
        intro i hi hm2i
        have hx : i / 3 < 3 := by omega
        have hy : i % 3 < 3 := by omega
        have hxy : 3 * (i / 3) + i % 3 = i := by omega
        rw [maskHasBit_sub511 f2 i (forbMaskZ3_lt m0 2) hi]
        cases hft : maskHasBit f2 i
        · rfl
        · exfalso
          rw [← hxy, maskHasBit_forbMaskZ3 m0 2 (i / 3) (i % 3) hx hy] at hft
          simp only [Bool.and_eq_true] at hft
          have hb0 := maskHasBit_layerMaskZ3 B 0 (i / 3) (i % 3) hx hy
          have hb1 := maskHasBit_layerMaskZ3 B 0 ((i / 3 + 2) % 3) (i % 3) (by omega) hy
          have hb2 := maskHasBit_layerMaskZ3 B 0 (i / 3) ((i % 3 + 2) % 3) hx (by omega)
          have hb3 := maskHasBit_layerMaskZ3 B 2 (i / 3) (i % 3) hx hy
          rw [hxy] at hb3
          exact hBcf (i / 3) hx (i % 3) hy 0 (by decide) 2 (by decide) (by decide)
            ⟨hb0.symm.trans hft.1.1, hb1.symm.trans hft.1.2, hb2.symm.trans hft.2, hb3.symm.trans hm2i⟩
      have ⟨hp1, heq1⟩ := maskPop9_le_of_sub m1 rem1 hm1_lt (by omega) hsub1
      have ⟨hp2, heq2⟩ := maskPop9_le_of_sub m2 rem2 hm2_lt (by omega) hsub2
      have hcb : card3DZ3 B = maskPop9 m0 + maskPop9 m1 + maskPop9 m2 := by
        unfold card3DZ3; rw [sumNat_range3]
        dsimp only [m0, m1, m2]
        rw [maskPop9_layerMaskZ3 B 0, maskPop9_layerMaskZ3 B 1, maskPop9_layerMaskZ3 B 2]
      have hchk := List.all_eq_true.mp checkC3Z3LayerBound_true m0 (List.mem_range.mpr hm0_lt)
      change (if maskPop9 m0 < 7 then true
              else if maskPop9 m0 + maskPop9 rem1 + maskPop9 rem2 ≤ 18 then true
              else (maskPop9 m0 + maskPop9 rem1 + maskPop9 rem2 == 19) && has3DCornerMasks m0 rem1 rem2) = true at hchk
      have hnotlt : ¬ (maskPop9 m0 < 7) := by omega
      simp only [hnotlt, ↓reduceIte] at hchk
      by_cases hub : maskPop9 m0 + maskPop9 rem1 + maskPop9 rem2 ≤ 18
      · omega
      · simp only [hub, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hchk
        by_cases h19 : card3DZ3 B ≤ 18
        · exact h19
        · exfalso
          have hm1eq : m1 = rem1 := heq1 (by omega)
          have hm2eq : m2 = rem2 := heq2 (by omega)
          have hcor := hchk.2
          rw [← hm1eq, ← hm2eq] at hcor
          unfold has3DCornerMasks at hcor
          simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true] at hcor
          obtain ⟨z, hz, x, hx, y, hy, d0, hd0, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩ := hcor
          have hget : ∀ zz < 3, (if (zz == 0) = true then m0 else if (zz == 1) = true then m1 else m2) =
                                layerMaskZ3 B zz := by
            intro zz hzz
            have : zz = 0 ∨ zz = 1 ∨ zz = 2 := by omega
            rcases this with rfl | rfl | rfl <;> rfl
          rw [hget z hz] at h1 h2 h3
          rw [hget ((z + (d0 + 1)) % 3) (by omega)] at h4
          rw [maskHasBit_layerMaskZ3 B z x y hx hy] at h1
          rw [maskHasBit_layerMaskZ3 B z ((x + (d0 + 1)) % 3) y (by omega) hy] at h2
          rw [maskHasBit_layerMaskZ3 B z x ((y + (d0 + 1)) % 3) hx (by omega)] at h3
          rw [maskHasBit_layerMaskZ3 B ((z + (d0 + 1)) % 3) x y hx hy] at h4
          exact hBcf x hx y hy z hz (d0 + 1) (by omega) (by omega) ⟨h1, h2, h3, h4⟩
    by_cases h0 : 7 ≤ s0
    · exact hshift 0 (by decide) h0
    · by_cases h1 : 7 ≤ s1
      · exact hshift 1 (by decide) h1
      · exact hshift 2 (by decide) (by omega)

/-- Coordinatewise addition in `𝔽₃ⁿ` (base-3 digits `< 3^n`). -/
def addF3 : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, x, y => (x % 3 + y % 3) % 3 + 3 * addF3 k (x / 3) (y / 3)

theorem addF3_zero_right (k m : Nat) (hm : m < 3 ^ k) : addF3 k m 0 = m := by
  induction k generalizing m with
  | zero => simp [addF3]; omega
  | succ j ih =>
    simp only [addF3]
    have hp : 3 ^ (j + 1) = 3 * 3 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
    have hdiv_lt : m / 3 < 3 ^ j := by omega
    have h0m : (0 : Nat) % 3 = 0 := rfl
    have h0d : (0 : Nat) / 3 = 0 := rfl
    rw [h0m, h0d, Nat.add_zero, Nat.mod_mod, ih (m / 3) hdiv_lt]
    have hdm := Nat.div_add_mod m 3; omega

def Is3DCornerFreeF3 (n : Nat) (A : Nat → Nat → Nat → Bool) : Prop :=
  ∀ x < 3 ^ n, ∀ y < 3 ^ n, ∀ z < 3 ^ n, ∀ d : Nat, 1 ≤ d → d < 3 ^ n →
    ¬ (A x y z = true ∧ A (addF3 n x d) y z = true ∧
       A x (addF3 n y d) z = true ∧ A x y (addF3 n z d) = true)

def card3DF3 (n : Nat) (A : Nat → Nat → Nat → Bool) : Nat :=
  sumNat (List.range (3 ^ n)) (fun x =>
    sumNat (List.range (3 ^ n)) (fun y =>
      sumNat (List.range (3 ^ n)) (fun z => if A x y z then 1 else 0)))

theorem sumNat_range_triple (M : Nat) (g : Nat → Nat) :
    sumNat (List.range (3 * M)) g =
    sumNat (List.range M) (fun q => g (3 * q) + g (3 * q + 1) + g (3 * q + 2)) := by
  induction M with
  | zero => simp [sumNat_nil]
  | succ k ih =>
    have h1 : 3 * (k + 1) = 3 * k + 3 := by omega
    rw [h1, List.range_succ, List.range_succ, List.range_succ,
        sumNat_append, sumNat_append, sumNat_append,
        sumNat_cons, sumNat_nil, sumNat_cons, sumNat_nil, sumNat_cons, sumNat_nil,
        Nat.add_zero, Nat.add_zero, Nat.add_zero, ih]
    rw [List.range_succ, sumNat_append, sumNat_cons, sumNat_nil, Nat.add_zero]
    omega

/-- **CROWN THEOREM (`S1-C2`): UNCONDITIONAL ALL-`n ≥ 1` 3D CORNERS CEILING ON `(𝔽₃ⁿ)³`!**
    Lifts exact `c₃(ℤ/3ℤ) = 18` via coset-fiber decomposition to prove
    `3 · c₃(𝔽₃ⁿ) ≤ 2 · 27ⁿ` for EVERY `n ≥ 1` (strictly beating `3/4` across ALL dimensions)! -/
theorem c3_f3_all_n_ge_1_two_thirds (k : Nat) (A : Nat → Nat → Nat → Bool)
    (hcf : Is3DCornerFreeF3 (k + 1) A) :
    3 * card3DF3 (k + 1) A ≤ 2 * 27 ^ (k + 1) := by
  have hfiber : ∀ qx < 3 ^ k, ∀ qy < 3 ^ k, ∀ qz < 3 ^ k,
      sumNat (List.range 3) (fun rx =>
        sumNat (List.range 3) (fun ry =>
          sumNat (List.range 3) (fun rz =>
            if A (3 * qx + rx) (3 * qy + ry) (3 * qz + rz) then 1 else 0))) ≤ 18 := by
    intro qx hqx qy hqy qz hqz
    let S : Nat → Nat → Nat → Bool := fun rx ry rz => A (3 * qx + rx) (3 * qy + ry) (3 * qz + rz)
    have hScf : Is3DCornerFreeZ3 S := by
      intro rx hrx ry hry rz hrz d hd1 hd3 ⟨h1, h2, h3, h4⟩
      have h3p : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hadd_eq : ∀ q r : Nat, q < 3 ^ k → r < 3 →
          addF3 (k + 1) (3 * q + r) d = 3 * q + (r + d) % 3 := by
        intro q r hq hr
        simp only [addF3]
        have h1' : (3 * q + r) % 3 = r := by omega
        have h2' : (3 * q + r) / 3 = q := by omega
        have h3' : d % 3 = d := by omega
        have h4' : d / 3 = 0 := by omega
        rw [h1', h2', h3', h4', addF3_zero_right k q hq]; omega
      have h3k_pos : 0 < 3 ^ k := Nat.pow_pos (by decide)
      have hd_lt : d < 3 ^ (k + 1) := by omega
      dsimp only [S] at h1 h2 h3 h4
      rw [← hadd_eq qx rx hqx hrx] at h2
      rw [← hadd_eq qy ry hqy hry] at h3
      rw [← hadd_eq qz rz hqz hrz] at h4
      exact hcf (3 * qx + rx) (by omega) (3 * qy + ry) (by omega) (3 * qz + rz) (by omega)
        d hd1 hd_lt ⟨h1, h2, h3, h4⟩
    have hub := c3_Z3_exact_eq_18.2 S hScf
    have hswap : card3DZ3 S =
        sumNat (List.range 3) (fun rx =>
          sumNat (List.range 3) (fun ry =>
            sumNat (List.range 3) (fun rz => if S rx ry rz then 1 else 0))) := by
      unfold card3DZ3
      rw [sumNat_swap (List.range 3) (List.range 3)]
      refine sumNat_congr _ _ _ (fun rx _ => sumNat_swap (List.range 3) (List.range 3) _)
    rw [← hswap]; exact hub
  have h3p : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have hsplit : card3DF3 (k + 1) A =
      sumNat (List.range (3 ^ k)) (fun qx =>
        sumNat (List.range (3 ^ k)) (fun qy =>
          sumNat (List.range (3 ^ k)) (fun qz =>
            sumNat (List.range 3) (fun rx =>
              sumNat (List.range 3) (fun ry =>
                sumNat (List.range 3) (fun rz =>
                  if A (3 * qx + rx) (3 * qy + ry) (3 * qz + rz) then 1 else 0)))))) := by
    have htriple : ∀ (f : Nat → Nat),
        sumNat (List.range (3 * 3 ^ k)) f =
        sumNat (List.range (3 ^ k)) (fun q => sumNat (List.range 3) (fun r => f (3 * q + r))) := by
      intro f; rw [sumNat_range_triple]
      exact sumNat_congr _ _ _ (fun q _ => by rw [sumNat_range3]; simp only [Nat.add_zero])
    unfold card3DF3
    rw [h3p, htriple]
    refine sumNat_congr _ _ _ (fun qx _ => ?_)
    have hy : ∀ rx : Nat,
        sumNat (List.range (3 * 3 ^ k)) (fun y =>
          sumNat (List.range (3 * 3 ^ k)) (fun z => if A (3 * qx + rx) y z then 1 else 0)) =
        sumNat (List.range (3 ^ k)) (fun qy =>
          sumNat (List.range 3) (fun ry =>
            sumNat (List.range (3 ^ k)) (fun qz =>
              sumNat (List.range 3) (fun rz =>
                if A (3 * qx + rx) (3 * qy + ry) (3 * qz + rz) then 1 else 0)))) := fun rx => by
      rw [htriple]
      refine sumNat_congr _ _ _ (fun qy _ => sumNat_congr _ _ _ (fun ry _ => htriple _))
    rw [sumNat_congr _ _ _ (fun rx _ => hy rx), sumNat_swap (List.range 3) (List.range (3 ^ k))]
    refine sumNat_congr _ _ _ (fun qy _ => ?_)
    have hsw2 : sumNat (List.range 3) (fun rx =>
        sumNat (List.range 3) (fun ry =>
          sumNat (List.range (3 ^ k)) (fun qz =>
            sumNat (List.range 3) (fun rz =>
              if A (3 * qx + rx) (3 * qy + ry) (3 * qz + rz) then 1 else 0)))) =
        sumNat (List.range 3) (fun rx =>
          sumNat (List.range (3 ^ k)) (fun qz =>
            sumNat (List.range 3) (fun ry =>
              sumNat (List.range 3) (fun rz =>
                if A (3 * qx + rx) (3 * qy + ry) (3 * qz + rz) then 1 else 0)))) :=
      sumNat_congr _ _ _ (fun rx _ => sumNat_swap (List.range 3) (List.range (3 ^ k)) _)
    rw [hsw2, sumNat_swap (List.range 3) (List.range (3 ^ k))]
  have htotal : card3DF3 (k + 1) A ≤ 18 * (3 ^ k * (3 ^ k * 3 ^ k)) := by
    rw [hsplit]
    have hstep : sumNat (List.range (3 ^ k)) (fun qx =>
        sumNat (List.range (3 ^ k)) (fun qy =>
          sumNat (List.range (3 ^ k)) (fun qz =>
            sumNat (List.range 3) (fun rx =>
              sumNat (List.range 3) (fun ry =>
                sumNat (List.range 3) (fun rz =>
                  if A (3 * qx + rx) (3 * qy + ry) (3 * qz + rz) then 1 else 0)))))) ≤
        sumNat (List.range (3 ^ k)) (fun _ => 18 * (3 ^ k * 3 ^ k)) := by
      refine sumNat_le_sumNat (List.range (3 ^ k)) _ _ (fun qx hqx => ?_)
      have h1 : sumNat (List.range (3 ^ k)) (fun qy =>
          sumNat (List.range (3 ^ k)) (fun qz =>
            sumNat (List.range 3) (fun rx =>
              sumNat (List.range 3) (fun ry =>
                sumNat (List.range 3) (fun rz =>
                  if A (3 * qx + rx) (3 * qy + ry) (3 * qz + rz) then 1 else 0))))) ≤
          sumNat (List.range (3 ^ k)) (fun _ => 18 * 3 ^ k) := by
        refine sumNat_le_sumNat (List.range (3 ^ k)) _ _ (fun qy hqy => ?_)
        have h2 := sumNat_le_sumNat (List.range (3 ^ k))
          (fun qz => sumNat (List.range 3) (fun rx =>
            sumNat (List.range 3) (fun ry =>
              sumNat (List.range 3) (fun rz =>
                if A (3 * qx + rx) (3 * qy + ry) (3 * qz + rz) then 1 else 0))))
          (fun _ => 18) (fun qz hqz =>
            hfiber qx (List.mem_range.mp hqx) qy (List.mem_range.mp hqy) qz (List.mem_range.mp hqz))
        rw [sumNat_const, List.length_range] at h2
        have hm : 3 ^ k * 18 = 18 * 3 ^ k := Nat.mul_comm _ _
        omega
      rw [sumNat_const, List.length_range] at h1
      have : 3 ^ k * (18 * 3 ^ k) = 18 * (3 ^ k * 3 ^ k) := by grind
      omega
    rw [sumNat_const, List.length_range] at hstep
    have : 3 ^ k * (18 * (3 ^ k * 3 ^ k)) = 18 * (3 ^ k * (3 ^ k * 3 ^ k)) := by grind
    omega
  have h27 : 27 ^ (k + 1) = 27 * (3 ^ k * (3 ^ k * 3 ^ k)) := by
    have h27k : 27 ^ k = 3 ^ k * (3 ^ k * 3 ^ k) := by
      have : 27 = 3 * (3 * 3) := by decide
      rw [this, Nat.mul_pow, Nat.mul_pow]
    rw [Nat.pow_succ, Nat.mul_comm, h27k]
  rw [h27]; omega

/-! ### Part 4: First Fleet Formalization of Axis-Aligned Squares `sq₂(G)` (`S1-B`) -/

def IsCornerFreeZ2 (N : Nat) (A : Nat → Nat → Bool) : Prop :=
  ∀ x < N, ∀ y < N, ∀ d : Nat, 1 ≤ d → d < N →
    ¬ (A x y = true ∧ A ((x + d) % N) y = true ∧ A x ((y + d) % N) = true)

def IsSquareFreeZ2 (N : Nat) (A : Nat → Nat → Bool) : Prop :=
  ∀ x < N, ∀ y < N, ∀ d : Nat, 1 ≤ d → d < N →
    ¬ (A x y = true ∧ A ((x + d) % N) y = true ∧
       A x ((y + d) % N) = true ∧ A ((x + d) % N) ((y + d) % N) = true)

def cardZ2 (N : Nat) (A : Nat → Nat → Bool) : Nat :=
  sumNat (List.range N) (fun x => sumNat (List.range N) (fun y => if A x y then 1 else 0))

theorem cornerFree_implies_squareFree_Z2 (N : Nat) (A : Nat → Nat → Bool)
    (h : IsCornerFreeZ2 N A) : IsSquareFreeZ2 N A :=
  fun x hx y hy d hd1 hdN ⟨h1, h2, h3, _⟩ => h x hx y hy d hd1 hdN ⟨h1, h2, h3⟩

def IsSquareFreeF2 (n : Nat) (A : Nat → Nat → Bool) : Prop :=
  ∀ x < 2 ^ n, ∀ y < 2 ^ n, ∀ d : Nat, 1 ≤ d → d < 2 ^ n →
    ¬ (A x y = true ∧ A (xorN n x d) y = true ∧
       A x (xorN n y d) = true ∧ A (xorN n x d) (xorN n y d) = true)

def cardF2 (n : Nat) (A : Nat → Nat → Bool) : Nat :=
  sumNat (List.range (2 ^ n)) (fun x =>
    sumNat (List.range (2 ^ n)) (fun y => if A x y then 1 else 0))

def checkSquareFreeF2 (n : Nat) (A : Nat → Nat → Bool) : Bool :=
  (List.range (2 ^ n)).all (fun x =>
    (List.range (2 ^ n)).all (fun y =>
      (List.range (2 ^ n - 1)).all (fun d0 =>
        let d := d0 + 1
        !(A x y && A (xorN n x d) y && A x (xorN n y d) && A (xorN n x d) (xorN n y d)))))

theorem isSquareFreeF2_of_check {n : Nat} {A : Nat → Nat → Bool}
    (h : checkSquareFreeF2 n A = true) : IsSquareFreeF2 n A := by
  intro x hx y hy d hd1 hdlt ⟨h1, h2, h3, h4⟩
  unfold checkSquareFreeF2 at h
  have c1 := List.all_eq_true.mp h x (List.mem_range.mpr hx)
  have c2 := List.all_eq_true.mp c1 y (List.mem_range.mpr hy)
  have c3 := List.all_eq_true.mp c2 (d - 1) (List.mem_range.mpr (by omega))
  have hdeq : d - 1 + 1 = d := by omega
  dsimp only at c3
  rw [hdeq, h1, h2, h3, h4] at c3; cases c3

def checkSquareFreeZ2 (N : Nat) (A : Nat → Nat → Bool) : Bool :=
  (List.range N).all (fun x =>
    (List.range N).all (fun y =>
      (List.range (N - 1)).all (fun d0 =>
        let d := d0 + 1
        !(A x y && A ((x + d) % N) y && A x ((y + d) % N) && A ((x + d) % N) ((y + d) % N)))))

theorem isSquareFreeZ2_of_check {N : Nat} {A : Nat → Nat → Bool}
    (h : checkSquareFreeZ2 N A = true) : IsSquareFreeZ2 N A := by
  intro x hx y hy d hd1 hdlt ⟨h1, h2, h3, h4⟩
  unfold checkSquareFreeZ2 at h
  have c1 := List.all_eq_true.mp h x (List.mem_range.mpr hx)
  have c2 := List.all_eq_true.mp c1 y (List.mem_range.mpr hy)
  have c3 := List.all_eq_true.mp c2 (d - 1) (List.mem_range.mpr (by omega))
  have hdeq : d - 1 + 1 = d := by omega
  dsimp only at c3
  rw [hdeq, h1, h2, h3, h4] at c3; cases c3

theorem sumNat_range_double (M : Nat) (g : Nat → Nat) :
    sumNat (List.range (2 * M)) g =
    sumNat (List.range M) (fun m => g (2 * m) + g (2 * m + 1)) := by
  induction M with
  | zero => simp [sumNat_nil]
  | succ k ih =>
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h1, List.range_succ, List.range_succ, sumNat_append, sumNat_append,
        sumNat_cons, sumNat_nil, sumNat_cons, sumNat_nil, Nat.add_zero, Nat.add_zero, ih]
    rw [List.range_succ, sumNat_append, sumNat_cons, sumNat_nil, Nat.add_zero]
    omega

theorem xorN_zero_right (j u : Nat) (hu : u < 2 ^ j) : xorN j u 0 = u := by
  induction j generalizing u with
  | zero => simp [xorN]; omega
  | succ r ihr =>
    simp only [xorN]
    have hp : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
    have hdiv : u / 2 < 2 ^ r := by omega
    have h0m : (0 : Nat) % 2 = 0 := rfl
    have h0d : (0 : Nat) / 2 = 0 := rfl
    rw [h0m, h0d, ihr (u / 2) hdiv]
    have hu2 : u % 2 = 0 ∨ u % 2 = 1 := by omega
    rcases hu2 with hu0 | hu1
    · simp only [hu0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; omega
    · simp only [hu1, show ((1 : Nat) != 0) = true by decide, ↓reduceIte]; omega

theorem xorN_one_even (k m : Nat) (hm : m < 2 ^ k) :
    xorN (k + 1) (2 * m) 1 = 2 * m + 1 := by
  simp only [xorN]
  have h1 : (2 * m) % 2 = 0 := by omega
  have h2 : (2 * m) / 2 = m := by omega
  have h3 : (1 : Nat) % 2 = 1 := rfl
  have h4 : (1 : Nat) / 2 = 0 := rfl
  rw [h1, h2, h3, h4, xorN_zero_right k m hm]
  simp; omega

/-- **CROWN THEOREM (`S1-B1`): UNIVERSAL ALL-`n ≥ 1` AXIS-ALIGNED SQUARE CEILING ON `(𝔽₂ⁿ)²`!** -/
theorem sq2_f2_universal_three_quarters_all_n (k : Nat) (A : Nat → Nat → Bool)
    (hsf : IsSquareFreeF2 (k + 1) A) :
    4 * cardF2 (k + 1) A ≤ 3 * 4 ^ (k + 1) := by
  have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have hcell : ∀ qx < 2 ^ k, ∀ qy < 2 ^ k,
      (if A (2 * qx) (2 * qy) then 1 else 0) +
      (if A (2 * qx + 1) (2 * qy) then 1 else 0) +
      (if A (2 * qx) (2 * qy + 1) then 1 else 0) +
      (if A (2 * qx + 1) (2 * qy + 1) then 1 else 0) ≤ 3 := by
    intro qx hqx qy hqy
    have h1lt : 1 < 2 ^ (k + 1) := by have := Nat.pow_pos (by decide : 0 < 2) (n := k); omega
    have hnot := hsf (2 * qx) (by omega) (2 * qy) (by omega) 1 (by decide) h1lt
    rw [xorN_one_even k qx hqx, xorN_one_even k qy hqy] at hnot
    cases h00 : A (2 * qx) (2 * qy) <;>
    cases h10 : A (2 * qx + 1) (2 * qy) <;>
    cases h01 : A (2 * qx) (2 * qy + 1) <;>
    cases h11 : A (2 * qx + 1) (2 * qy + 1)
    all_goals try decide
    exact absurd ⟨h00, h10, h01, h11⟩ hnot
  have hcard : cardF2 (k + 1) A ≤ 3 * (2 ^ k * 2 ^ k) := by
    unfold cardF2
    rw [hp, sumNat_range_double]
    have hrew : sumNat (List.range (2 ^ k)) (fun qx =>
        sumNat (List.range (2 * 2 ^ k)) (fun y => if A (2 * qx) y then 1 else 0) +
        sumNat (List.range (2 * 2 ^ k)) (fun y => if A (2 * qx + 1) y then 1 else 0)) =
      sumNat (List.range (2 ^ k)) (fun qx =>
        sumNat (List.range (2 ^ k)) (fun qy =>
          (if A (2 * qx) (2 * qy) then 1 else 0) +
          (if A (2 * qx + 1) (2 * qy) then 1 else 0) +
          (if A (2 * qx) (2 * qy + 1) then 1 else 0) +
          (if A (2 * qx + 1) (2 * qy + 1) then 1 else 0))) := by
      refine sumNat_congr _ _ _ (fun qx _ => ?_)
      rw [sumNat_range_double, sumNat_range_double, ← sumNat_add]
      exact sumNat_congr _ _ _ (fun qy _ => by omega)
    rw [hrew]
    have hub : sumNat (List.range (2 ^ k)) (fun qx =>
        sumNat (List.range (2 ^ k)) (fun qy =>
          (if A (2 * qx) (2 * qy) then 1 else 0) +
          (if A (2 * qx + 1) (2 * qy) then 1 else 0) +
          (if A (2 * qx) (2 * qy + 1) then 1 else 0) +
          (if A (2 * qx + 1) (2 * qy + 1) then 1 else 0))) ≤
        sumNat (List.range (2 ^ k)) (fun _ => 3 * 2 ^ k) := by
      refine sumNat_le_sumNat (List.range (2 ^ k)) _ _ (fun qx hqx => ?_)
      have h1 := sumNat_le_sumNat (List.range (2 ^ k))
        (fun qy =>
          (if A (2 * qx) (2 * qy) then 1 else 0) +
          (if A (2 * qx + 1) (2 * qy) then 1 else 0) +
          (if A (2 * qx) (2 * qy + 1) then 1 else 0) +
          (if A (2 * qx + 1) (2 * qy + 1) then 1 else 0))
        (fun _ => 3) (fun qy hqy =>
          hcell qx (List.mem_range.mp hqx) qy (List.mem_range.mp hqy))
      rw [sumNat_const, List.length_range] at h1
      have hm : 2 ^ k * 3 = 3 * 2 ^ k := Nat.mul_comm _ _
      omega
    rw [sumNat_const, List.length_range] at hub
    have : 2 ^ k * (3 * 2 ^ k) = 3 * (2 ^ k * 2 ^ k) := by grind
    omega
  have h4p : 4 ^ (k + 1) = 4 * (2 ^ k * 2 ^ k) := by
    have h4k : 4 ^ k = 2 ^ k * 2 ^ k := by
      have : 4 = 2 * 2 := by decide
      rw [this, Nat.mul_pow]
    rw [Nat.pow_succ, Nat.mul_comm, h4k]
  rw [h4p]; omega

def witSqF21 (x y : Nat) : Bool := decide (!(x == 1 && y == 1))

def witSqF22 (x y : Nat) : Bool :=
  [(0,0),(0,1),(0,2),(1,0),(1,2),(1,3),(2,1),(2,2),(2,3),(3,0),(3,1),(3,3)].contains (x, y)

theorem sq2_f2_exact_n1_and_n2 :
    (IsSquareFreeF2 1 witSqF21 ∧ cardF2 1 witSqF21 = 3 ∧
      ∀ A, IsSquareFreeF2 1 A → cardF2 1 A ≤ 3) ∧
    (IsSquareFreeF2 2 witSqF22 ∧ cardF2 2 witSqF22 = 12 ∧
      ∀ A, IsSquareFreeF2 2 A → cardF2 2 A ≤ 12) := by
  refine ⟨⟨isSquareFreeF2_of_check (by decide +kernel), by decide +kernel, fun A hA => ?_⟩,
          ⟨isSquareFreeF2_of_check (by decide +kernel), by decide +kernel, fun A hA => ?_⟩⟩
  · have h := sq2_f2_universal_three_quarters_all_n 0 A hA
    change 4 * cardF2 1 A ≤ 3 * 4 ^ 1 at h; omega
  · have h := sq2_f2_universal_three_quarters_all_n 1 A hA
    change 4 * cardF2 2 A ≤ 3 * 4 ^ 2 at h; omega

def witSqZ2 (x y : Nat) : Bool := decide (!(x == 1 && y == 1))
def witSqZ3 (x y : Nat) : Bool := [(0,0),(0,1),(1,0),(1,2),(2,1),(2,2)].contains (x, y)
def witSqZ4 (x y : Nat) : Bool :=
  [(0,0),(0,1),(0,2),(0,3),(1,0),(1,2),(2,0),(2,1),(3,1),(3,3)].contains (x, y)
def witSqZ5 (x y : Nat) : Bool :=
  [(0,0),(0,1),(0,2),(0,3),(1,0),(1,2),(1,4),(2,2),(2,3),(2,4),(3,0),(3,1),(3,4),(4,1),(4,3),(4,4)].contains (x, y)

def sqEdgesForVertex (N v : Nat) : List Nat :=
  (List.range N).flatMap (fun a =>
    (List.range N).flatMap (fun b =>
      (List.range (N - 1)).filterMap (fun d0 =>
        let d := d0 + 1
        let p0 := a * N + b
        let p1 := ((a + d) % N) * N + b
        let p2 := a * N + (b + d) % N
        let p3 := ((a + d) % N) * N + (b + d) % N
        let mx := max (max p0 p1) (max p2 p3)
        if mx == v then
          some ((1 <<< p0) ||| (1 <<< p1) ||| (1 <<< p2) ||| (1 <<< p3))
        else none)))

def noSqFreeFrom (N target : Nat) (edgesByV : Array (List Nat)) : Nat → Nat → Nat → Bool
  | v, chosen, cnt =>
    if target ≤ cnt then false
    else if cnt + (N * N - v) < target then true
    else if v < N * N then
      let nc := chosen ||| (1 <<< v)
      let ok := (edgesByV.getD v []).all (fun em => (nc &&& em) != em)
      let b1 := if ok then noSqFreeFrom N target edgesByV (v + 1) nc (cnt + 1) else true
      b1 && noSqFreeFrom N target edgesByV (v + 1) chosen cnt
    else true
termination_by v _ _ => N * N - v

theorem check_sqZ_edges_sound (N : Nat) (hN : 2 ≤ N) (A : Nat → Nat → Bool)
    (hsf : IsSquareFreeZ2 N A) (v : Nat)
    (mask : Nat)
    (hmask : ∀ u < v + 1, (mask &&& (1 <<< u) == (1 <<< u)) = A (u / N) (u % N)) :
    ∀ em ∈ sqEdgesForVertex N v, (mask &&& em) != em := by
  intro em hem
  unfold sqEdgesForVertex at hem
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap] at hem
  obtain ⟨a, ha, b, hb, d0, hd0, hsome⟩ := hem
  split at hsome
  · next hcond =>
    simp only [Option.some.injEq] at hsome
    subst hsome
    have hmx := beq_iff_eq.mp hcond
    let d := d0 + 1
    let p0 := a * N + b
    let p1 := ((a + d) % N) * N + b
    let p2 := a * N + (b + d) % N
    let p3 := ((a + d) % N) * N + (b + d) % N
    have hp0 : p0 < v + 1 := by dsimp only [p0]; omega
    have hp1 : p1 < v + 1 := by dsimp only [p1, d]; omega
    have hp2 : p2 < v + 1 := by dsimp only [p2, d]; omega
    have hp3 : p3 < v + 1 := by dsimp only [p3, d]; omega
    simp only [bne_iff_ne, ne_eq]
    intro heq
    have hbit : ∀ p : Nat, (mask &&& ((1 <<< p0) ||| (1 <<< p1) ||| (1 <<< p2) ||| (1 <<< p3))) =
        ((1 <<< p0) ||| (1 <<< p1) ||| (1 <<< p2) ||| (1 <<< p3)) →
        (p = p0 ∨ p = p1 ∨ p = p2 ∨ p = p3) →
        (mask &&& (1 <<< p) == (1 <<< p)) = true := by
      intro p hm hor
      rw [beq_iff_eq]
      have hsub : ((1 <<< p0) ||| (1 <<< p1) ||| (1 <<< p2) ||| (1 <<< p3)) &&& (1 <<< p) = (1 <<< p) := by
        rcases hor with rfl | rfl | rfl | rfl <;>
          (apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_or]; grind)
      calc mask &&& (1 <<< p)
          = mask &&& (((1 <<< p0) ||| (1 <<< p1) ||| (1 <<< p2) ||| (1 <<< p3)) &&& (1 <<< p)) := by rw [hsub]
        _ = (mask &&& ((1 <<< p0) ||| (1 <<< p1) ||| (1 <<< p2) ||| (1 <<< p3))) &&& (1 <<< p) := by rw [Nat.and_assoc]
        _ = ((1 <<< p0) ||| (1 <<< p1) ||| (1 <<< p2) ||| (1 <<< p3)) &&& (1 <<< p) := by rw [hm]
        _ = 1 <<< p := hsub
    have hA0 : A a b = true := by
      have := hbit p0 heq (Or.inl rfl); rw [hmask p0 hp0] at this
      have hdiv : p0 / N = a := by dsimp only [p0]; rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb]; omega
      have hmod : p0 % N = b := by dsimp only [p0]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
      rwa [hdiv, hmod] at this
    have hA1 : A ((a + d) % N) b = true := by
      have := hbit p1 heq (Or.inr (Or.inl rfl)); rw [hmask p1 hp1] at this
      have hdiv : p1 / N = (a + d) % N := by dsimp only [p1]; rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb]; omega
      have hmod : p1 % N = b := by dsimp only [p1]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
      rwa [hdiv, hmod] at this
    have hA2 : A a ((b + d) % N) = true := by
      have := hbit p2 heq (Or.inr (Or.inr (Or.inl rfl))); rw [hmask p2 hp2] at this
      have hb' : (b + d) % N < N := Nat.mod_lt _ (by omega)
      have hdiv : p2 / N = a := by dsimp only [p2]; rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb']; omega
      have hmod : p2 % N = (b + d) % N := by dsimp only [p2]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb']
      rwa [hdiv, hmod] at this
    have hA3 : A ((a + d) % N) ((b + d) % N) = true := by
      have := hbit p3 heq (Or.inr (Or.inr (Or.inr rfl))); rw [hmask p3 hp3] at this
      have hb' : (b + d) % N < N := Nat.mod_lt _ (by omega)
      have hdiv : p3 / N = (a + d) % N := by dsimp only [p3]; rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb']; omega
      have hmod : p3 % N = (b + d) % N := by dsimp only [p3]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb']
      rwa [hdiv, hmod] at this
    exact hsf a ha b hb d (by omega) (by omega) ⟨hA0, hA1, hA2, hA3⟩
  · cases hsome

def prefixMask (N : Nat) (A : Nat → Nat → Bool) : Nat → Nat
  | 0 => 0
  | v + 1 => prefixMask N A v ||| (if A (v / N) (v % N) then (1 <<< v) else 0)

def prefixCnt (N : Nat) (A : Nat → Nat → Bool) : Nat → Nat
  | 0 => 0
  | v + 1 => prefixCnt N A v + (if A (v / N) (v % N) then 1 else 0)

theorem prefixMask_testBit (N : Nat) (A : Nat → Nat → Bool) (v i : Nat) :
    Nat.testBit (prefixMask N A v) i = (decide (i < v) && A (i / N) (i % N)) := by
  induction v with
  | zero => simp [prefixMask]
  | succ k ih =>
    simp only [prefixMask]
    rw [Nat.testBit_or, ih]
    by_cases hik : i = k
    · subst hik
      have h1 : decide (i < i) = false := by simp
      have h2 : decide (i < i + 1) = true := by simp
      rw [h1, h2, Bool.false_and, Bool.false_or, Bool.true_and]
      cases hA : A (i / N) (i % N)
      · simp
      · simp [Nat.testBit_shiftLeft]
    · have hbit0 : Nat.testBit (if A (k / N) (k % N) then (1 <<< k) else 0) i = false := by
        cases hA : A (k / N) (k % N)
        · simp
        · simp only [↓reduceIte, Nat.testBit_shiftLeft]
          by_cases hle : k ≤ i
          · have hpos : 0 < i - k := by omega
            have htb : Nat.testBit 1 (i - k) = false := by
              cases hdiff : i - k with
              | zero => omega
              | succ m =>
                have : 1 / 2 ^ (m + 1) = 0 := Nat.div_eq_of_lt (by
                  have := Nat.pow_pos (by decide : 0 < 2) (n := m)
                  rw [Nat.pow_succ]; omega)
                simp [Nat.testBit, Nat.shiftRight_eq_div_pow, this]
            simp [hle, htb]
          · simp [hle]
      rw [hbit0, Bool.or_false]
      have hiff : decide (i < k) = decide (i < k + 1) := by
        by_cases h : i < k <;> simp [h, show i < k + 1 ↔ i < k by omega]
      rw [hiff]

theorem prefixMask_bit (N : Nat) (A : Nat → Nat → Bool) (v u : Nat) (hu : u < v) :
    (prefixMask N A v &&& (1 <<< u) == (1 <<< u)) = A (u / N) (u % N) := by
  have h1 : ∀ m : Nat, (m &&& (1 <<< u) == (1 <<< u)) = Nat.testBit m u := by
    intro m
    by_cases htb : Nat.testBit m u = true
    · rw [htb, beq_iff_eq]
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.testBit_shiftLeft]
      by_cases hiu : i = u
      · subst hiu; simp [htb]
      · by_cases hle : u ≤ i
        · have hpos : 0 < i - u := by omega
          have htb1 : Nat.testBit 1 (i - u) = false := by
            cases hdiff : i - u with
            | zero => omega
            | succ r =>
              have : 1 / 2 ^ (r + 1) = 0 := Nat.div_eq_of_lt (by
                have := Nat.pow_pos (by decide : 0 < 2) (n := r)
                rw [Nat.pow_succ]; omega)
              simp [Nat.testBit, Nat.shiftRight_eq_div_pow, this]
          simp [hle, htb1]
        · simp [hle]
    · have htbf : Nat.testBit m u = false := Bool.eq_false_iff.mpr htb
      rw [htbf, beq_eq_false_iff_ne]
      intro heq
      have htest := congrArg (fun x => Nat.testBit x u) heq
      rw [Nat.testBit_and, htbf, Bool.false_and] at htest
      have h1u : Nat.testBit (1 <<< u) u = true := by simp [Nat.testBit_shiftLeft]
      rw [h1u] at htest; cases htest
  rw [h1, prefixMask_testBit, decide_eq_true hu, Bool.true_and]

theorem prefixCnt_eq_cardZ2 (N : Nat) (hN : 0 < N) (A : Nat → Nat → Bool) :
    prefixCnt N A (N * N) = cardZ2 N A := by
  have hgen : ∀ a : Nat, prefixCnt N A (a * N) =
      sumNat (List.range a) (fun x => sumNat (List.range N) (fun y => if A x y then 1 else 0)) := by
    intro a
    induction a with
    | zero => simp [prefixCnt, sumNat_nil]
    | succ k ih =>
      have hrow : ∀ r : Nat, r ≤ N →
          prefixCnt N A (k * N + r) =
          prefixCnt N A (k * N) + sumNat (List.range r) (fun y => if A k y then 1 else 0) := by
        intro r hr
        induction r with
        | zero => simp [sumNat_nil]
        | succ m ihm =>
          have hstep : k * N + (m + 1) = (k * N + m) + 1 := by omega
          rw [hstep]; simp only [prefixCnt]
          rw [ihm (by omega), sumNat_range_succ]
          have hdiv : (k * N + m) / N = k := by
            rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt (by omega)]; omega
          have hmod : (k * N + m) % N = m := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          rw [hdiv, hmod]; omega
      have hmul : (k + 1) * N = k * N + N := by rw [Nat.add_mul, Nat.one_mul]
      rw [hmul, hrow N (Nat.le_refl N), ih, sumNat_range_succ]
  exact hgen N

theorem noSqFreeFrom_sound (N target : Nat) (hN : 2 ≤ N)
    (edgesByV : Array (List Nat))
    (hedges : ∀ v < N * N, edgesByV.getD v [] = sqEdgesForVertex N v)
    (A : Nat → Nat → Bool) (hsf : IsSquareFreeZ2 N A)
    (v : Nat) (hv : v ≤ N * N)
    (hchk : noSqFreeFrom N target edgesByV v (prefixMask N A v) (prefixCnt N A v) = true) :
    prefixCnt N A (N * N) < target := by
  have hrem : ∀ u : Nat, u ≤ N * N → prefixCnt N A (N * N) ≤ prefixCnt N A u + (N * N - u) := by
    intro u hu
    have hstep : ∀ d : Nat, prefixCnt N A (u + d) ≤ prefixCnt N A u + d := by
      intro d
      induction d with
      | zero => simp
      | succ j ihj =>
        have : u + (j + 1) = (u + j) + 1 := by omega
        rw [this]; simp only [prefixCnt]; split <;> omega
    have h := hstep (N * N - u)
    have heq : u + (N * N - u) = N * N := by omega
    rw [heq] at h; exact h
  unfold noSqFreeFrom at hchk
  by_cases hge : target ≤ prefixCnt N A v
  · simp only [hge, ↓reduceIte] at hchk; cases hchk
  · simp only [hge, ↓reduceIte] at hchk
    by_cases hbound : prefixCnt N A v + (N * N - v) < target
    · have hr := hrem v hv; omega
    · simp only [hbound, ↓reduceIte] at hchk
      by_cases hvlt : v < N * N
      · simp only [hvlt, ↓reduceIte, Bool.and_eq_true] at hchk
        by_cases hAv : A (v / N) (v % N) = true
        · have hnc : prefixMask N A (v + 1) = prefixMask N A v ||| (1 <<< v) := by
            simp only [prefixMask, hAv, ↓reduceIte]
          have hcnt : prefixCnt N A (v + 1) = prefixCnt N A v + 1 := by
            simp only [prefixCnt, hAv, ↓reduceIte]
          have hok : (edgesByV.getD v []).all (fun em => ((prefixMask N A v ||| (1 <<< v)) &&& em) != em) = true := by
            rw [hedges v hvlt, List.all_eq_true]
            intro em hem
            rw [← hnc]
            exact check_sqZ_edges_sound N hN A hsf v (prefixMask N A (v + 1))
              (fun u hu => prefixMask_bit N A (v + 1) u hu) em hem
          have h1 := hchk.1
          simp only [hok, ↓reduceIte] at h1
          rw [← hnc, ← hcnt] at h1
          exact noSqFreeFrom_sound N target hN edgesByV hedges A hsf (v + 1) (by omega) h1
        · have hAvf : A (v / N) (v % N) = false := Bool.eq_false_iff.mpr hAv
          have hnc : prefixMask N A (v + 1) = prefixMask N A v := by
            simp only [prefixMask, hAvf, Bool.false_eq_true, ↓reduceIte, Nat.or_zero]
          have hcnt : prefixCnt N A (v + 1) = prefixCnt N A v := by
            simp only [prefixCnt, hAvf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          have h2 := hchk.2
          rw [← hnc, ← hcnt] at h2
          exact noSqFreeFrom_sound N target hN edgesByV hedges A hsf (v + 1) (by omega) h2
      · have hveq : v = N * N := by omega
        subst hveq; omega
termination_by N * N - v

def edgesArr (N : Nat) : Array (List Nat) :=
  (List.range (N * N)).toArray.map (sqEdgesForVertex N)

theorem edgesArr_getD (N v : Nat) (hv : v < N * N) :
    (edgesArr N).getD v [] = sqEdgesForVertex N v := by
  unfold edgesArr
  simp [Array.getD, hv]

theorem noSqFreeFrom_fix0 (N target : Nat) (hN : 2 ≤ N)
    (hchk : noSqFreeFrom N target (edgesArr N) 1 1 1 = true)
    (A : Nat → Nat → Bool) (hsf : IsSquareFreeZ2 N A) :
    cardZ2 N A < target := by
  by_cases h0 : cardZ2 N A = 0
  · by_cases ht : target = 0
    · subst ht; unfold noSqFreeFrom at hchk; simp at hchk
    · omega
  · have hex : ∃ x0 < N, ∃ y0 < N, A x0 y0 = true := by
      by_cases hall : ∀ x < N, ∀ y < N, A x y = false
      · exfalso
        have hc0 : cardZ2 N A = 0 := by
          unfold cardZ2
          have h1 : sumNat (List.range N) (fun x => sumNat (List.range N) (fun y => if A x y then 1 else 0)) =
                    sumNat (List.range N) (fun _ => 0) := by
            refine sumNat_congr _ _ _ (fun x hx => ?_)
            have h2 : sumNat (List.range N) (fun y => if A x y then 1 else 0) =
                      sumNat (List.range N) (fun _ => 0) :=
              sumNat_congr _ _ _ (fun y hy => by rw [hall x (List.mem_range.mp hx) y (List.mem_range.mp hy)]; rfl)
            rw [h2, sumNat_const, Nat.mul_zero]
          rw [h1, sumNat_const, Nat.mul_zero]
        exact h0 hc0
      · have hex_x : ∃ x < N, ¬ (∀ y < N, A x y = false) := by
          exact Classical.byContradiction (fun h => hall (fun x hx =>
            Classical.byContradiction (fun hy => h ⟨x, hx, hy⟩)))
        obtain ⟨x0, hx0, hnx⟩ := hex_x
        have hex_y : ∃ y < N, A x0 y = true := by
          exact Classical.byContradiction (fun h => hnx (fun y hy => by
            cases hA : A x0 y
            · rfl
            · exact absurd ⟨y, hy, hA⟩ h))
        obtain ⟨y0, hy0, hA0⟩ := hex_y
        exact ⟨x0, hx0, y0, hy0, hA0⟩
    obtain ⟨x0, hx0, y0, hy0, hA0⟩ := hex
    let B : Nat → Nat → Bool := fun x y => A ((x + x0) % N) ((y + y0) % N)
    have hBsf : IsSquareFreeZ2 N B := by
      intro x hx y hy d hd1 hdN ⟨h1, h2, h3, h4⟩
      dsimp only [B] at h1 h2 h3 h4
      have hm1 : ((x + d) % N + x0) % N = ((x + x0) % N + d) % N := by
        calc ((x + d) % N + x0) % N = ((x + d) + x0) % N := by rw [Nat.mod_add_mod]
          _ = ((x + x0) + d) % N := by congr 1; omega
          _ = ((x + x0) % N + d) % N := by rw [Nat.mod_add_mod]
      have hm2 : ((y + d) % N + y0) % N = ((y + y0) % N + d) % N := by
        calc ((y + d) % N + y0) % N = ((y + y0) + d) % N := by rw [Nat.mod_add_mod]; congr 1; omega
          _ = ((y + y0) % N + d) % N := by rw [Nat.mod_add_mod]
      rw [hm1] at h2 h4; rw [hm2] at h3 h4
      exact hsf ((x + x0) % N) (Nat.mod_lt _ (by omega)) ((y + y0) % N) (Nat.mod_lt _ (by omega))
        d hd1 hdN ⟨h1, h2, h3, h4⟩
    have hrot : ∀ (m s : Nat) (g : Nat → Nat), s < m →
        sumNat (List.range m) (fun i => g ((i + s) % m)) = sumNat (List.range m) g := by
      intro m s g hs
      have hsplit : List.range m = List.range (m - s) ++ (List.range s).map (fun j => (m - s) + j) := by
        apply List.ext_getElem (by simp; omega)
        intro i hi1 hi2
        rw [List.getElem_range]
        by_cases hlt : i < m - s
        · rw [List.getElem_append_left (by simp; omega), List.getElem_range]
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_range, List.getElem_map, List.getElem_range]; omega
      have hsplit2 : List.range m = List.range s ++ (List.range (m - s)).map (fun j => s + j) := by
        apply List.ext_getElem (by simp; omega)
        intro i hi1 hi2
        rw [List.getElem_range]
        by_cases hlt : i < s
        · rw [List.getElem_append_left (by simp; omega), List.getElem_range]
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_range, List.getElem_map, List.getElem_range]; omega
      conv => lhs; rw [hsplit]
      conv => rhs; rw [hsplit2]
      rw [sumNat_append, sumNat_append, sumNat_map, sumNat_map, Nat.add_comm]
      congr 1
      · refine sumNat_congr _ _ _ (fun j hj => ?_)
        have hjlt := List.mem_range.mp hj
        have : ((m - s) + j + s) % m = j := by
          have heq : (m - s) + j + s = j + 1 * m := by omega
          rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [this]
      · refine sumNat_congr _ _ _ (fun j hj => ?_)
        have hjlt := List.mem_range.mp hj
        rw [Nat.mod_eq_of_lt (by omega), Nat.add_comm]
    have hBcard : cardZ2 N B = cardZ2 N A := by
      unfold cardZ2; dsimp only [B]
      have hinner : ∀ x : Nat,
          sumNat (List.range N) (fun y => if A ((x + x0) % N) ((y + y0) % N) then 1 else 0) =
          sumNat (List.range N) (fun y => if A ((x + x0) % N) y then 1 else 0) := fun x =>
        hrot N y0 (fun y => if A ((x + x0) % N) y then 1 else 0) hy0
      rw [sumNat_congr _ _ _ (fun x _ => hinner x)]
      exact hrot N x0 (fun x => sumNat (List.range N) (fun y => if A x y then 1 else 0)) hx0
    rw [← hBcard, ← prefixCnt_eq_cardZ2 N (by omega) B]
    have hB0 : B 0 0 = true := by
      dsimp only [B]; rw [Nat.zero_add, Nat.zero_add, Nat.mod_eq_of_lt hx0, Nat.mod_eq_of_lt hy0]; exact hA0
    have hpm1 : prefixMask N B 1 = 1 := by
      simp only [prefixMask, Nat.zero_div, Nat.zero_mod, hB0, ↓reduceIte]; rfl
    have hpc1 : prefixCnt N B 1 = 1 := by
      simp only [prefixCnt, Nat.zero_div, Nat.zero_mod, hB0, ↓reduceIte]
    have hchk' : noSqFreeFrom N target (edgesArr N) 1 (prefixMask N B 1) (prefixCnt N B 1) = true := by
      rw [hpm1, hpc1]; exact hchk
    exact noSqFreeFrom_sound N target hN (edgesArr N) (edgesArr_getD N) B hBsf 1 (by
      have : 2 * 2 ≤ N * N := Nat.mul_le_mul hN hN; omega) hchk'

/-- Row-pigeonhole symmetry theorem for `sq₂(ℤ/5ℤ) ≤ 16` (`4,548` pure-kernel nodes). -/
theorem sq2_Z5_upper_16 (A : Nat → Nat → Bool) (hsf : IsSquareFreeZ2 5 A) :
    cardZ2 5 A ≤ 16 := by
  have hchk4 : noSqFreeFrom 5 17 (edgesArr 5) 5 15 4 = true := by decide +kernel
  have hchk5 : noSqFreeFrom 5 17 (edgesArr 5) 5 31 5 = true := by decide +kernel
  by_cases hle16 : cardZ2 5 A ≤ 16
  · exact hle16
  · exfalso
    have hge17 : 17 ≤ cardZ2 5 A := by omega
    have hrow : ∃ x0 < 5, 4 ≤ sumNat (List.range 5) (fun y => if A x0 y then 1 else 0) := by
      obtain ⟨x0, hx0m, havg⟩ := exists_ge_avg (List.range 5) (by decide)
        (fun x => sumNat (List.range 5) (fun y => if A x y then 1 else 0))
      have hx0 : x0 < 5 := List.mem_range.mp hx0m
      rw [List.length_range] at havg
      unfold cardZ2 at hge17
      exact ⟨x0, hx0, by omega⟩
    obtain ⟨x0, hx0, hrow_ge⟩ := hrow
    have hy0_ex : ∃ y0 < 5, ∀ j < 4, A x0 ((j + y0) % 5) = true := by
      by_cases hall : ∀ y < 5, A x0 y = true
      · exact ⟨0, by decide, fun j hj => by rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]; exact hall j (by omega)⟩
      · have hex_f : ∃ ymiss < 5, A x0 ymiss = false :=
          Classical.byContradiction (fun hnf => hall (fun y hy => by
            cases hA : A x0 y
            · exact absurd ⟨y, hy, hA⟩ hnf
            · rfl))
        obtain ⟨ymiss, hym_lt, hym_f⟩ := hex_f
        have hother : ∀ y < 5, y ≠ ymiss → A x0 y = true := by
          intro y hy hne
          cases hAy : A x0 y
          · exfalso
            have hle3 : sumNat (List.range 5) (fun z => if A x0 z then 1 else 0) ≤ 3 := by
              have hle := sumNat_le_sumNat (List.range 5)
                (fun z => if A x0 z then 1 else 0)
                (fun z => if z == ymiss || z == y then 0 else 1) (fun z _ => by
                  by_cases h1 : z = ymiss
                  · subst h1; simp [hym_f]
                  · by_cases h2 : z = y
                    · subst h2; simp [hAy]
                    · simp [h1, h2]; split <;> decide)
              have hsum3_chk : (List.range 5).all (fun u =>
                  (List.range 5).all (fun v =>
                    u == v || (sumNat (List.range 5) (fun z => if z == u || z == v then 0 else 1) == 3))) = true := by
                decide +kernel
              have h1 := List.all_eq_true.mp hsum3_chk ymiss (List.mem_range.mpr hym_lt)
              have h2 := List.all_eq_true.mp h1 y (List.mem_range.mpr hy)
              have hne' : (ymiss == y) = false := beq_eq_false_iff_ne.mpr (fun h => hne h.symm)
              simp only [hne', Bool.false_or, beq_iff_eq] at h2
              omega
            omega
          · rfl
        refine ⟨(ymiss + 1) % 5, Nat.mod_lt _ (by decide), fun j hj => ?_⟩
        exact hother _ (Nat.mod_lt _ (by decide)) (by omega)
    obtain ⟨y0, hy0, hrow4⟩ := hy0_ex
    let B : Nat → Nat → Bool := fun x y => A ((x + x0) % 5) ((y + y0) % 5)
    have hBsf : IsSquareFreeZ2 5 B := by
      intro x hx y hy d hd1 hd5 ⟨h1, h2, h3, h4⟩
      dsimp only [B] at h1 h2 h3 h4
      have hm1 : ((x + d) % 5 + x0) % 5 = ((x + x0) % 5 + d) % 5 := by omega
      have hm2 : ((y + d) % 5 + y0) % 5 = ((y + y0) % 5 + d) % 5 := by omega
      rw [hm1] at h2 h4; rw [hm2] at h3 h4
      exact hsf ((x + x0) % 5) (by omega) ((y + y0) % 5) (by omega) d hd1 hd5 ⟨h1, h2, h3, h4⟩
    have hrot5 : ∀ (s : Nat) (g : Nat → Nat), s < 5 →
        sumNat (List.range 5) (fun i => g ((i + s) % 5)) = sumNat (List.range 5) g := by
      intro s g hs
      rw [sumNat_range5, sumNat_range5]
      have : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · simp only [show (0 + 0) % 5 = 0 by decide, show (1 + 0) % 5 = 1 by decide,
          show (2 + 0) % 5 = 2 by decide, show (3 + 0) % 5 = 3 by decide, show (4 + 0) % 5 = 4 by decide]
      · simp only [show (0 + 1) % 5 = 1 by decide, show (1 + 1) % 5 = 2 by decide,
          show (2 + 1) % 5 = 3 by decide, show (3 + 1) % 5 = 4 by decide, show (4 + 1) % 5 = 0 by decide]; omega
      · simp only [show (0 + 2) % 5 = 2 by decide, show (1 + 2) % 5 = 3 by decide,
          show (2 + 2) % 5 = 4 by decide, show (3 + 2) % 5 = 0 by decide, show (4 + 2) % 5 = 1 by decide]; omega
      · simp only [show (0 + 3) % 5 = 3 by decide, show (1 + 3) % 5 = 4 by decide,
          show (2 + 3) % 5 = 0 by decide, show (3 + 3) % 5 = 1 by decide, show (4 + 3) % 5 = 2 by decide]; omega
      · simp only [show (0 + 4) % 5 = 4 by decide, show (1 + 4) % 5 = 0 by decide,
          show (2 + 4) % 5 = 1 by decide, show (3 + 4) % 5 = 2 by decide, show (4 + 4) % 5 = 3 by decide]; omega
    have hBcard : cardZ2 5 B = cardZ2 5 A := by
      unfold cardZ2; dsimp only [B]
      have hinner : ∀ x : Nat,
          sumNat (List.range 5) (fun y => if A ((x + x0) % 5) ((y + y0) % 5) then 1 else 0) =
          sumNat (List.range 5) (fun y => if A ((x + x0) % 5) y then 1 else 0) := fun x =>
        hrot5 y0 (fun y => if A ((x + x0) % 5) y then 1 else 0) hy0
      rw [sumNat_congr _ _ _ (fun x _ => hinner x)]
      exact hrot5 x0 (fun x => sumNat (List.range 5) (fun y => if A x y then 1 else 0)) hx0
    have hB0j : ∀ j < 4, B 0 j = true := fun j hj => by
      dsimp only [B]; rw [Nat.zero_add, Nat.mod_eq_of_lt hx0]; exact hrow4 j hj
    have h00 := hB0j 0 (by decide)
    have h01 := hB0j 1 (by decide)
    have h02 := hB0j 2 (by decide)
    have h03 := hB0j 3 (by decide)
    cases h04 : B 0 4
    · have hpm5 : prefixMask 5 B 5 = 15 := by simp [prefixMask, h00, h01, h02, h03, h04]
      have hpc5 : prefixCnt 5 B 5 = 4 := by simp [prefixCnt, h00, h01, h02, h03, h04]
      have hchk4' : noSqFreeFrom 5 17 (edgesArr 5) 5 (prefixMask 5 B 5) (prefixCnt 5 B 5) = true := by
        rw [hpm5, hpc5]; exact hchk4
      have hlt := noSqFreeFrom_sound 5 17 (by decide) (edgesArr 5) (edgesArr_getD 5) B hBsf 5 (by decide) hchk4'
      rw [prefixCnt_eq_cardZ2 5 (by decide) B, hBcard] at hlt; omega
    · have hpm5 : prefixMask 5 B 5 = 31 := by simp [prefixMask, h00, h01, h02, h03, h04]
      have hpc5 : prefixCnt 5 B 5 = 5 := by simp [prefixCnt, h00, h01, h02, h03, h04]
      have hchk5' : noSqFreeFrom 5 17 (edgesArr 5) 5 (prefixMask 5 B 5) (prefixCnt 5 B 5) = true := by
        rw [hpm5, hpc5]; exact hchk5
      have hlt := noSqFreeFrom_sound 5 17 (by decide) (edgesArr 5) (edgesArr_getD 5) B hBsf 5 (by decide) hchk5'
      rw [prefixCnt_eq_cardZ2 5 (by decide) B, hBcard] at hlt; omega

/-- **CROWN THEOREM (`S1-B2`): EXACT PURE-KERNEL AXIS-ALIGNED SQUARE EXTREMALS `sq₂(ℤ/Nℤ)` (`N = 2..5`)!** -/
theorem sq2_cyclic_exact_N2_to_N5 :
    (IsSquareFreeZ2 2 witSqZ2 ∧ cardZ2 2 witSqZ2 = 3 ∧ ∀ A, IsSquareFreeZ2 2 A → cardZ2 2 A ≤ 3) ∧
    (IsSquareFreeZ2 3 witSqZ3 ∧ cardZ2 3 witSqZ3 = 6 ∧ ∀ A, IsSquareFreeZ2 3 A → cardZ2 3 A ≤ 6) ∧
    (IsSquareFreeZ2 4 witSqZ4 ∧ cardZ2 4 witSqZ4 = 10 ∧ ∀ A, IsSquareFreeZ2 4 A → cardZ2 4 A ≤ 10) ∧
    (IsSquareFreeZ2 5 witSqZ5 ∧ cardZ2 5 witSqZ5 = 16 ∧ ∀ A, IsSquareFreeZ2 5 A → cardZ2 5 A ≤ 16) := by
  have hu2 : noSqFreeFrom 2 4 (edgesArr 2) 1 1 1 = true := by decide +kernel
  have hu3 : noSqFreeFrom 3 7 (edgesArr 3) 1 1 1 = true := by decide +kernel
  have hu4 : noSqFreeFrom 4 11 (edgesArr 4) 1 1 1 = true := by decide +kernel
  refine ⟨⟨isSquareFreeZ2_of_check (by decide +kernel), by decide +kernel,
            fun A hA => Nat.le_of_lt_succ (noSqFreeFrom_fix0 2 4 (by decide) hu2 A hA)⟩,
          ⟨isSquareFreeZ2_of_check (by decide +kernel), by decide +kernel,
            fun A hA => Nat.le_of_lt_succ (noSqFreeFrom_fix0 3 7 (by decide) hu3 A hA)⟩,
          ⟨isSquareFreeZ2_of_check (by decide +kernel), by decide +kernel,
            fun A hA => Nat.le_of_lt_succ (noSqFreeFrom_fix0 4 11 (by decide) hu4 A hA)⟩,
          ⟨isSquareFreeZ2_of_check (by decide +kernel), by decide +kernel, sq2_Z5_upper_16⟩⟩

end Wave4Singularities.S1
