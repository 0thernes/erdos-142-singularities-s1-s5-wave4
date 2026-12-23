/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Wave-4 Five Grand Singularities (S1-S5) — Shared Zero-Mathlib Core (`Core.lean`):
- Exact integer summation (`sumInt`, `sumNat`), exact product (`prodNat`)
- Exact Lagrange Cauchy–Schwarz over `ℤ`
- Exact natural-number weighted AM–GM (`nat_weighted_am_gm_list`) and exact zero-log
  Gibbs / log-sum inequality (`zero_log_gibbs_inequality`) powering zero-log
  Shannon entropy & Rényi-2 comparison without floats or logarithms
- Exact primality, Bézout / modular inverse, Chinese Remainder Theorem, and
  pure-kernel Hensel lifting (`hensel_lift_odd_prime_quad`, `hensel_lift_two_adic_quad`)

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, `autoImplicit = false`.
-/

namespace Wave4Singularities.Core

/-! ### Part 1: Exact Summation & Product Primitives -/

def sumNat {α : Type} (L : List α) (f : α → Nat) : Nat :=
  L.foldl (fun acc x => acc + f x) 0

def sumInt {α : Type} (L : List α) (f : α → Int) : Int :=
  L.foldl (fun acc x => acc + f x) 0

def prodNat {α : Type} (L : List α) (f : α → Nat) : Nat :=
  L.foldl (fun acc x => acc * f x) 1

theorem sumNat_foldl_shift {α : Type} (L : List α) (f : α → Nat) (a : Nat) :
    L.foldl (fun acc x => acc + f x) a = a + sumNat L f := by
  induction L generalizing a with
  | nil => simp [sumNat]
  | cons x xs ih =>
    simp only [List.foldl_cons, sumNat]
    rw [ih (a + f x), ih (0 + f x)]
    omega

theorem sumNat_nil {α : Type} (f : α → Nat) : sumNat ([] : List α) f = 0 := rfl

theorem sumNat_cons {α : Type} (x : α) (xs : List α) (f : α → Nat) :
    sumNat (x :: xs) f = f x + sumNat xs f := by
  unfold sumNat; simp only [List.foldl_cons, Nat.zero_add]; exact sumNat_foldl_shift xs f (f x)

theorem sumNat_append {α : Type} (L1 L2 : List α) (f : α → Nat) :
    sumNat (L1 ++ L2) f = sumNat L1 f + sumNat L2 f := by
  induction L1 with
  | nil => simp [sumNat_nil]
  | cons x xs ih => simp only [List.cons_append, sumNat_cons, ih]; omega

theorem sumNat_map {α β : Type} (L : List α) (g : α → β) (f : β → Nat) :
    sumNat (L.map g) f = sumNat L (fun x => f (g x)) := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, sumNat_cons, ih]

theorem sumNat_congr {α : Type} (L : List α) (f g : α → Nat)
    (h : ∀ x ∈ L, f x = g x) : sumNat L f = sumNat L g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [sumNat_cons, sumNat_cons, h x (List.mem_cons_self ..)]
    rw [ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem sumNat_le_sumNat {α : Type} (L : List α) (f g : α → Nat)
    (h : ∀ x ∈ L, f x ≤ g x) : sumNat L f ≤ sumNat L g := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    rw [sumNat_cons, sumNat_cons]
    exact Nat.add_le_add (h x (List.mem_cons_self ..)) (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem sumNat_add {α : Type} (L : List α) (f g : α → Nat) :
    sumNat L (fun x => f x + g x) = sumNat L f + sumNat L g := by
  induction L with
  | nil => simp [sumNat_nil]
  | cons x xs ih => simp only [sumNat_cons, ih]; omega

theorem sumNat_const {α : Type} (L : List α) (c : Nat) :
    sumNat L (fun _ => c) = L.length * c := by
  induction L with
  | nil => simp [sumNat_nil]
  | cons x xs ih =>
    simp only [sumNat_cons, List.length_cons, ih, Nat.add_mul, Nat.one_mul]
    omega

theorem sumNat_mul_left {α : Type} (L : List α) (c : Nat) (f : α → Nat) :
    sumNat L (fun x => c * f x) = c * sumNat L f := by
  induction L with
  | nil => simp [sumNat_nil]
  | cons x xs ih => rw [sumNat_cons, sumNat_cons, ih, Nat.mul_add]

theorem sumNat_mul_right {α : Type} (L : List α) (c : Nat) (f : α → Nat) :
    sumNat L (fun x => f x * c) = sumNat L f * c := by
  induction L with
  | nil => simp [sumNat_nil]
  | cons x xs ih => rw [sumNat_cons, sumNat_cons, ih, Nat.add_mul]

theorem sumNat_swap {α β : Type} (L1 : List α) (L2 : List β) (f : α → β → Nat) :
    sumNat L1 (fun a => sumNat L2 (fun b => f a b)) =
    sumNat L2 (fun b => sumNat L1 (fun a => f a b)) := by
  induction L1 with
  | nil =>
    rw [sumNat_nil]
    have h0 : sumNat L2 (fun _ => 0) = 0 := by rw [sumNat_const, Nat.mul_zero]
    exact h0.symm
  | cons x xs ih =>
    rw [sumNat_cons, ih]
    symm
    have hstep : sumNat L2 (fun b => sumNat (x :: xs) (fun a => f a b)) =
                 sumNat L2 (fun b => f x b + sumNat xs (fun a => f a b)) :=
      sumNat_congr L2 _ _ (fun b _ => sumNat_cons x xs (fun a => f a b))
    rw [hstep, sumNat_add]

theorem sumNat_pos_mem {α : Type} {L : List α} {f : α → Nat} {x : α} (hx : x ∈ L) :
    f x ≤ sumNat L f := by
  induction L with
  | nil => cases hx
  | cons a t ih =>
    rw [sumNat_cons]
    rcases List.mem_cons.mp hx with rfl | ht
    · omega
    · have := ih ht; omega

theorem sumNat_range_succ (n : Nat) (f : Nat → Nat) :
    sumNat (List.range (n + 1)) f = sumNat (List.range n) f + f n := by
  rw [List.range_succ, sumNat_append, sumNat_cons, sumNat_nil, Nat.add_zero]

theorem exists_ge_avg {α : Type} (L : List α) (hL : L ≠ []) (f : α → Nat) :
    ∃ x ∈ L, sumNat L f ≤ L.length * f x := by
  induction L with
  | nil => exact absurd rfl hL
  | cons a t ih =>
    cases t with
    | nil =>
      refine ⟨a, List.mem_cons_self .., ?_⟩
      simp [sumNat_cons, sumNat_nil]
    | cons b bs =>
      obtain ⟨m, hm, hle⟩ := ih (by simp)
      by_cases hcmp : f a ≤ f m
      · refine ⟨m, List.mem_cons_of_mem a hm, ?_⟩
        rw [sumNat_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
      · refine ⟨a, List.mem_cons_self .., ?_⟩
        rw [sumNat_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        have hmul : (b :: bs).length * f m ≤ (b :: bs).length * f a :=
          Nat.mul_le_mul_left _ (by omega)
        omega

theorem sumInt_foldl_shift {α : Type} (L : List α) (f : α → Int) (a : Int) :
    L.foldl (fun acc x => acc + f x) a = a + sumInt L f := by
  induction L generalizing a with
  | nil => simp [sumInt]
  | cons x xs ih =>
    simp only [List.foldl_cons, sumInt]
    rw [ih (a + f x), ih (0 + f x)]
    omega

theorem sumInt_nil {α : Type} (f : α → Int) : sumInt ([] : List α) f = 0 := rfl

theorem sumInt_cons {α : Type} (x : α) (xs : List α) (f : α → Int) :
    sumInt (x :: xs) f = f x + sumInt xs f := by
  unfold sumInt; simp only [List.foldl_cons, Int.zero_add]; exact sumInt_foldl_shift xs f (f x)

theorem sumInt_append {α : Type} (L1 L2 : List α) (f : α → Int) :
    sumInt (L1 ++ L2) f = sumInt L1 f + sumInt L2 f := by
  induction L1 with
  | nil => simp [sumInt_nil]
  | cons x xs ih => simp only [List.cons_append, sumInt_cons, ih]; omega

theorem sumInt_map {α β : Type} (L : List α) (g : α → β) (f : β → Int) :
    sumInt (L.map g) f = sumInt L (fun x => f (g x)) := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, sumInt_cons, ih]

theorem sumInt_congr {α : Type} (L : List α) (f g : α → Int)
    (h : ∀ x ∈ L, f x = g x) : sumInt L f = sumInt L g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [sumInt_cons, sumInt_cons, h x (List.mem_cons_self ..),
        ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem sumInt_add {α : Type} (L : List α) (f g : α → Int) :
    sumInt L (fun x => f x + g x) = sumInt L f + sumInt L g := by
  induction L with
  | nil => simp [sumInt_nil]
  | cons x xs ih => simp only [sumInt_cons, ih]; omega

theorem sumInt_sub {α : Type} (L : List α) (f g : α → Int) :
    sumInt L (fun x => f x - g x) = sumInt L f - sumInt L g := by
  induction L with
  | nil => simp [sumInt_nil]
  | cons x xs ih => simp only [sumInt_cons, ih]; omega

theorem sumInt_const {α : Type} (L : List α) (c : Int) :
    sumInt L (fun _ => c) = (L.length : Int) * c := by
  induction L with
  | nil => simp [sumInt_nil]
  | cons x xs ih =>
    rw [sumInt_cons, ih, List.length_cons, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    omega

theorem sumInt_mul_left {α : Type} (L : List α) (c : Int) (f : α → Int) :
    sumInt L (fun x => c * f x) = c * sumInt L f := by
  induction L with
  | nil => simp [sumInt_nil]
  | cons x xs ih => rw [sumInt_cons, sumInt_cons, ih, Int.mul_add]

theorem sumInt_mul_right {α : Type} (L : List α) (c : Int) (f : α → Int) :
    sumInt L (fun x => f x * c) = sumInt L f * c := by
  induction L with
  | nil => simp [sumInt_nil]
  | cons x xs ih => rw [sumInt_cons, sumInt_cons, ih, Int.add_mul]

theorem sumInt_le_sumInt {α : Type} (L : List α) (f g : α → Int)
    (h : ∀ x ∈ L, f x ≤ g x) : sumInt L f ≤ sumInt L g := by
  induction L with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    rw [sumInt_cons, sumInt_cons]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

theorem sumInt_nonneg {α : Type} (L : List α) (f : α → Int)
    (h : ∀ x ∈ L, 0 ≤ f x) : 0 ≤ sumInt L f := by
  have h0 : sumInt L (fun _ => (0 : Int)) = 0 := by rw [sumInt_const]; simp
  rw [← h0]
  exact sumInt_le_sumInt L _ f h

theorem sumInt_swap {α β : Type} (L1 : List α) (L2 : List β) (f : α → β → Int) :
    sumInt L1 (fun a => sumInt L2 (fun b => f a b)) =
    sumInt L2 (fun b => sumInt L1 (fun a => f a b)) := by
  induction L1 with
  | nil =>
    rw [sumInt_nil]
    have h0 : sumInt L2 (fun _ => (0 : Int)) = 0 := by rw [sumInt_const]; simp
    exact h0.symm
  | cons x xs ih =>
    rw [sumInt_cons, ih]
    symm
    have hstep : sumInt L2 (fun b => sumInt (x :: xs) (fun a => f a b)) =
                 sumInt L2 (fun b => f x b + sumInt xs (fun a => f a b)) :=
      sumInt_congr L2 _ _ (fun b _ => sumInt_cons x xs (fun a => f a b))
    rw [hstep, sumInt_add]

theorem sumInt_ofNat {α : Type} (L : List α) (f : α → Nat) :
    sumInt L (fun x => (f x : Int)) = (sumNat L f : Int) := by
  induction L with
  | nil => rfl
  | cons x xs ih => rw [sumInt_cons, sumNat_cons, ih]; omega

theorem prodNat_foldl_shift {α : Type} (L : List α) (f : α → Nat) (a : Nat) :
    L.foldl (fun acc x => acc * f x) a = a * prodNat L f := by
  induction L generalizing a with
  | nil => simp [prodNat]
  | cons x xs ih =>
    simp only [List.foldl_cons, prodNat]
    rw [ih (a * f x), ih (1 * f x), Nat.one_mul, Nat.mul_assoc]

theorem prodNat_nil {α : Type} (f : α → Nat) : prodNat ([] : List α) f = 1 := rfl

theorem prodNat_cons {α : Type} (x : α) (xs : List α) (f : α → Nat) :
    prodNat (x :: xs) f = f x * prodNat xs f := by
  unfold prodNat; simp only [List.foldl_cons, Nat.one_mul]; exact prodNat_foldl_shift xs f (f x)

theorem prodNat_append {α : Type} (L1 L2 : List α) (f : α → Nat) :
    prodNat (L1 ++ L2) f = prodNat L1 f * prodNat L2 f := by
  induction L1 with
  | nil => simp [prodNat_nil]
  | cons x xs ih => simp only [List.cons_append, prodNat_cons, ih, Nat.mul_assoc]

theorem prodNat_congr {α : Type} (L : List α) (f g : α → Nat)
    (h : ∀ x ∈ L, f x = g x) : prodNat L f = prodNat L g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [prodNat_cons, prodNat_cons, h x (List.mem_cons_self ..),
        ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem prodNat_le_prodNat {α : Type} (L : List α) (f g : α → Nat)
    (h : ∀ x ∈ L, f x ≤ g x) : prodNat L f ≤ prodNat L g := by
  induction L with
  | nil => exact Nat.le_refl 1
  | cons x xs ih =>
    rw [prodNat_cons, prodNat_cons]
    exact Nat.mul_le_mul (h x (List.mem_cons_self ..)) (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem prodNat_mul {α : Type} (L : List α) (f g : α → Nat) :
    prodNat L (fun x => f x * g x) = prodNat L f * prodNat L g := by
  induction L with
  | nil => simp [prodNat_nil]
  | cons x xs ih =>
    rw [prodNat_cons, prodNat_cons, prodNat_cons, ih]
    grind

theorem prodNat_pow {α : Type} (L : List α) (f : α → Nat) (k : Nat) :
    prodNat L (fun x => f x ^ k) = (prodNat L f) ^ k := by
  induction L with
  | nil => simp [prodNat_nil]
  | cons x xs ih =>
    rw [prodNat_cons, prodNat_cons, ih, Nat.mul_pow]

theorem prodNat_const_pow {α : Type} (L : List α) (c : Nat) (e : α → Nat) :
    prodNat L (fun x => c ^ e x) = c ^ sumNat L e := by
  induction L with
  | nil => simp [prodNat_nil, sumNat_nil]
  | cons x xs ih =>
    rw [prodNat_cons, sumNat_cons, ih, Nat.pow_add]

theorem prodNat_pos {α : Type} (L : List α) (f : α → Nat)
    (h : ∀ x ∈ L, 0 < f x) : 0 < prodNat L f := by
  induction L with
  | nil => simp [prodNat_nil]
  | cons x xs ih =>
    rw [prodNat_cons]
    exact Nat.mul_pos (h x (List.mem_cons_self ..)) (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem prodNat_dvd_of_mem {α : Type} (L : List α) (f : α → Nat) {x : α} (hx : x ∈ L) :
    f x ∣ prodNat L f := by
  induction L with
  | nil => cases hx
  | cons y ys ih =>
    rw [prodNat_cons]
    rcases List.mem_cons.mp hx with rfl | hy
    · exact Nat.dvd_mul_right _ _
    · obtain ⟨k, hk⟩ := ih hy; exact ⟨f y * k, by rw [hk]; grind⟩

theorem prodNat_swap {α β : Type} (L1 : List α) (L2 : List β) (f : α → β → Nat) :
    prodNat L1 (fun a => prodNat L2 (fun b => f a b)) =
    prodNat L2 (fun b => prodNat L1 (fun a => f a b)) := by
  induction L1 with
  | nil =>
    rw [prodNat_nil]
    have h1 : prodNat L2 (fun _ => 1) = 1 := by
      induction L2 with
      | nil => rfl
      | cons _ t iht => rw [prodNat_cons, Nat.one_mul, iht]
    exact h1.symm
  | cons x xs ih =>
    rw [prodNat_cons, ih]
    symm
    have hstep : prodNat L2 (fun b => prodNat (x :: xs) (fun a => f a b)) =
                 prodNat L2 (fun b => f x b * prodNat xs (fun a => f a b)) :=
      prodNat_congr L2 _ _ (fun b _ => prodNat_cons x xs (fun a => f a b))
    rw [hstep, prodNat_mul]

/-! ### Part 2: Exact Integer Lagrange Cauchy–Schwarz -/

theorem int_lagrange_identity {α : Type} (L : List α) (f g : α → Int) :
    2 * (sumInt L (fun x => f x * f x) * sumInt L (fun x => g x * g x) -
         sumInt L (fun x => f x * g x) * sumInt L (fun x => f x * g x)) =
    sumInt L (fun x => sumInt L (fun y => (f x * g y - f y * g x) * (f x * g y - f y * g x))) := by
  have hsq : ∀ x y : α,
      (f x * g y - f y * g x) * (f x * g y - f y * g x) =
      (f x * f x) * (g y * g y) + (f y * f y) * (g x * g x) - 2 * ((f x * g x) * (f y * g y)) := by
    intro x y; grind
  have h1 : sumInt L (fun x => sumInt L (fun y => (f x * g y - f y * g x) * (f x * g y - f y * g x))) =
            sumInt L (fun x => sumInt L (fun y =>
              ((f x * f x) * (g y * g y) + (f y * f y) * (g x * g x)) -
              2 * ((f x * g x) * (f y * g y)))) :=
    sumInt_congr L _ _ (fun x _ => sumInt_congr L _ _ (fun y _ => hsq x y))
  rw [h1]
  have h2 : sumInt L (fun x => sumInt L (fun y =>
              ((f x * f x) * (g y * g y) + (f y * f y) * (g x * g x)) -
              2 * ((f x * g x) * (f y * g y)))) =
            sumInt L (fun x => sumInt L (fun y => (f x * f x) * (g y * g y))) +
            sumInt L (fun x => sumInt L (fun y => (f y * f y) * (g x * g x))) -
            sumInt L (fun x => sumInt L (fun y => 2 * ((f x * g x) * (f y * g y)))) := by
    have hstep : ∀ x : α,
        sumInt L (fun y => ((f x * f x) * (g y * g y) + (f y * f y) * (g x * g x)) -
                           2 * ((f x * g x) * (f y * g y))) =
        (sumInt L (fun y => (f x * f x) * (g y * g y)) +
         sumInt L (fun y => (f y * f y) * (g x * g x))) -
        sumInt L (fun y => 2 * ((f x * g x) * (f y * g y))) := fun x => by
      rw [sumInt_sub, sumInt_add]
    rw [sumInt_congr L _ _ (fun x _ => hstep x), sumInt_sub, sumInt_add]
  rw [h2]
  have t1 : sumInt L (fun x => sumInt L (fun y => (f x * f x) * (g y * g y))) =
            sumInt L (fun x => f x * f x) * sumInt L (fun y => g y * g y) := by
    rw [sumInt_congr L _ _ (fun x _ => sumInt_mul_left L (f x * f x) (fun y => g y * g y)),
        sumInt_mul_right]
  have t2 : sumInt L (fun x => sumInt L (fun y => (f y * f y) * (g x * g x))) =
            sumInt L (fun y => f y * f y) * sumInt L (fun x => g x * g x) := by
    rw [sumInt_congr L _ _ (fun x _ => sumInt_mul_right L (g x * g x) (fun y => f y * f y)),
        sumInt_mul_left]
  have t3 : sumInt L (fun x => sumInt L (fun y => 2 * ((f x * g x) * (f y * g y)))) =
            2 * (sumInt L (fun x => f x * g x) * sumInt L (fun y => f y * g y)) := by
    have hin : ∀ x : α,
        sumInt L (fun y => 2 * ((f x * g x) * (f y * g y))) =
        2 * ((f x * g x) * sumInt L (fun y => f y * g y)) := fun x => by
      rw [sumInt_mul_left, sumInt_mul_left]
    rw [sumInt_congr L _ _ (fun x _ => hin x), sumInt_mul_left, sumInt_mul_right]
  rw [t1, t2, t3]; omega

theorem int_cauchy_schwarz {α : Type} (L : List α) (f g : α → Int) :
    sumInt L (fun x => f x * g x) * sumInt L (fun x => f x * g x) ≤
    sumInt L (fun x => f x * f x) * sumInt L (fun x => g x * g x) := by
  have hlag := int_lagrange_identity L f g
  have hnn : 0 ≤ sumInt L (fun x => sumInt L (fun y => (f x * g y - f y * g x) * (f x * g y - f y * g x))) := by
    refine sumInt_nonneg L _ (fun x _ => sumInt_nonneg L _ (fun y _ => ?_))
    have hsq : ∀ z : Int, 0 ≤ z * z := fun z => by
      rcases Int.le_total 0 z with hz | hz
      · exact Int.mul_nonneg hz hz
      · have hneg : 0 ≤ -z := by omega
        have := Int.mul_nonneg hneg hneg
        have heq : (-z) * (-z) = z * z := by grind
        omega
    exact hsq _
  omega

theorem int_cauchy_schwarz_ones {α : Type} (L : List α) (f : α → Int) :
    sumInt L f * sumInt L f ≤ (L.length : Int) * sumInt L (fun x => f x * f x) := by
  have hcs := int_cauchy_schwarz L (fun _ => (1 : Int)) f
  have h1 : sumInt L (fun x => (1 : Int) * f x) = sumInt L f :=
    sumInt_congr L _ _ (fun x _ => Int.one_mul (f x))
  have h2 : sumInt L (fun _ => (1 : Int) * 1) = (L.length : Int) := by
    have := sumInt_const L (1 : Int); simpa using this
  rw [h1, h2] at hcs
  exact hcs

/-! ### Part 3: Exact Natural-Number Weighted AM–GM (`Zero-Log Shannon Engine`) -/

/-- Bernoulli's inequality in pure `ℕ`: `a^n + n * a^(n-1) * b ≤ (a + b)^n`. -/
theorem nat_pow_add_ge_lin (a b n : Nat) :
    a ^ n + n * a ^ (n - 1) * b ≤ (a + b) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have h1 : (a + b) ^ (m + 1 + 1) = (a + b) ^ (m + 1) * (a + b) := Nat.pow_succ _ _
      rw [h1]
      have hmul : (a ^ (m + 1) + (m + 1) * a ^ m * b) * (a + b) ≤ (a + b) ^ (m + 1) * (a + b) :=
        Nat.mul_le_mul_right (a + b) (by simpa using ih)
      have hp : a ^ (m + 1 + 1) = a ^ (m + 1) * a := Nat.pow_succ a (m + 1)
      have hp2 : a ^ (m + 1) = a ^ m * a := Nat.pow_succ a m
      have hexp : (a ^ (m + 1) + (m + 1) * a ^ m * b) * (a + b) =
                  a ^ (m + 1 + 1) + (m + 1 + 1) * a ^ (m + 1) * b + (m + 1) * a ^ m * b * b := by
        rw [hp, hp2]; grind
      have hsub : m + 1 + 1 - 1 = m + 1 := by omega
      rw [hsub]
      omega

/-- Helper: weighted 2-point AM–GM when `x ≤ y`. -/
theorem nat_weighted_am_gm_two_le (u v x y : Nat) (hxy : x ≤ y) :
    (u + v) ^ (u + v) * x ^ u * y ^ v ≤ (u * x + v * y) ^ (u + v) := by
  induction v with
  | zero => simp [Nat.mul_pow]
  | succ w ihw =>
    by_cases huw : u + w = 0
    · have hu0 : u = 0 := by omega
      have hw0 : w = 0 := by omega
      subst hu0; subst hw0; simp
    · let n := u + w
      let A := u * x + w * y
      have hAn : A ≤ n * y := by
        have hux : u * x ≤ u * y := Nat.mul_le_mul_left u hxy
        have hny : n * y = u * y + w * y := Nat.add_mul u w y
        dsimp only [A]
        omega
      let δ := n * y - A
      have hsplit : n * (A + y) = (n + 1) * A + δ := by
        have h1 : n * (A + y) = n * A + n * y := Nat.mul_add n A y
        have h2 : (n + 1) * A = n * A + A := by rw [Nat.add_mul, Nat.one_mul]
        dsimp only [δ]
        omega
      have hbern := nat_pow_add_ge_lin ((n + 1) * A) δ (n + 1)
      rw [Nat.add_sub_cancel, ← hsplit] at hbern
      have hrhs : ((n + 1) * A) ^ (n + 1) + (n + 1) * ((n + 1) * A) ^ n * δ =
                  (n + 1) ^ (n + 1) * A ^ n * (n * y) := by
        have hp1 : ((n + 1) * A) ^ (n + 1) = ((n + 1) * A) ^ n * ((n + 1) * A) := Nat.pow_succ _ _
        have hp2 : ((n + 1) * A) ^ n = (n + 1) ^ n * A ^ n := Nat.mul_pow _ _ _
        have hp3 : (n + 1) ^ (n + 1) = (n + 1) ^ n * (n + 1) := Nat.pow_succ _ _
        have hAd : A + δ = n * y := by dsimp only [δ]; omega
        calc ((n + 1) * A) ^ (n + 1) + (n + 1) * ((n + 1) * A) ^ n * δ
            = ((n + 1) * A) ^ n * (n + 1) * A + ((n + 1) * A) ^ n * (n + 1) * δ := by grind
          _ = ((n + 1) * A) ^ n * (n + 1) * (A + δ) := by rw [← Nat.mul_add]
          _ = (n + 1) ^ n * A ^ n * (n + 1) * (n * y) := by rw [hp2, hAd]
          _ = (n + 1) ^ (n + 1) * A ^ n * (n * y) := by rw [hp3]; grind
      rw [hrhs, Nat.mul_pow] at hbern
      have hn_pos : 0 < n := by dsimp only [n]; omega
      have hcancel : (n + 1) ^ (n + 1) * A ^ n * y ≤ n ^ n * (A + y) ^ (n + 1) := by
        have hL : n ^ (n + 1) * (A + y) ^ (n + 1) = n * (n ^ n * (A + y) ^ (n + 1)) := by
          rw [Nat.pow_succ]; grind
        have hR : (n + 1) ^ (n + 1) * A ^ n * (n * y) = n * ((n + 1) ^ (n + 1) * A ^ n * y) := by grind
        rw [hL, hR] at hbern
        exact Nat.le_of_mul_le_mul_left hbern hn_pos
      have hcomb : n ^ n * ((n + 1) ^ (n + 1) * x ^ u * y ^ (w + 1)) ≤
                   n ^ n * (A + y) ^ (n + 1) := by
        have h1 : (n + 1) ^ (n + 1) * y * (n ^ n * x ^ u * y ^ w) ≤
                  (n + 1) ^ (n + 1) * y * A ^ n := Nat.mul_le_mul_left _ ihw
        have h2 : (n + 1) ^ (n + 1) * y * (n ^ n * x ^ u * y ^ w) =
                  n ^ n * ((n + 1) ^ (n + 1) * x ^ u * y ^ (w + 1)) := by
          rw [Nat.pow_succ y w]; grind
        have h3 : (n + 1) ^ (n + 1) * y * A ^ n = (n + 1) ^ (n + 1) * A ^ n * y := by grind
        rw [h2, h3] at h1
        exact Nat.le_trans h1 hcancel
      have hfin := Nat.le_of_mul_le_mul_left hcomb (Nat.pow_pos hn_pos)
      have hAeq : u * x + (w + 1) * y = A + y := by
        dsimp only [A]; rw [Nat.add_mul, Nat.one_mul]; omega
      have hneq : u + (w + 1) = n + 1 := by dsimp only [n]; omega
      rw [hAeq, hneq]
      exact hfin

/-- Exact weighted 2-point AM–GM in `ℕ`: for ALL `u, v, x, y : Nat`,
    `(u + v)^(u + v) * x^u * y^v ≤ (u * x + v * y)^(u + v)`. -/
theorem nat_weighted_am_gm_two (u v x y : Nat) :
    (u + v) ^ (u + v) * x ^ u * y ^ v ≤ (u * x + v * y) ^ (u + v) := by
  by_cases hxy : x ≤ y
  · exact nat_weighted_am_gm_two_le u v x y hxy
  · have hsym := nat_weighted_am_gm_two_le v u y x (by omega)
    have h1 : v + u = u + v := Nat.add_comm v u
    have h2 : v * y + u * x = u * x + v * y := Nat.add_comm _ _
    rw [h1, h2] at hsym
    have h3 : (u + v) ^ (u + v) * x ^ u * y ^ v = (u + v) ^ (u + v) * y ^ v * x ^ u := by grind
    rw [h3]; exact hsym

/-- **UNIVERSAL WEIGHTED AM–GM OVER ANY LIST IN PURE `ℕ` (ZERO FLOATS, ZERO LOGS!):**
    For any list `L`, nonnegative weights `w : α → Nat` with `W = ∑ w_i`, and values `a : α → Nat`:
    `W^W * ∏_{x ∈ L} (a x)^(w x) ≤ (∑_{x ∈ L} w x * a x)^W`. -/
theorem nat_weighted_am_gm_list {α : Type} (L : List α) (w a : α → Nat) :
    (sumNat L w) ^ (sumNat L w) * prodNat L (fun x => a x ^ w x) ≤
    (sumNat L (fun x => w x * a x)) ^ (sumNat L w) := by
  induction L with
  | nil => simp [sumNat_nil, prodNat_nil]
  | cons x xs ih =>
    rw [sumNat_cons, prodNat_cons, sumNat_cons]
    let u := w x
    let V := sumNat xs w
    let S := sumNat xs (fun y => w y * a y)
    let P := prodNat xs (fun y => a y ^ w y)
    by_cases hV0 : V = 0
    · have hwa : ∀ y ∈ xs, w y = 0 := fun y hy => by
        have hle := sumNat_pos_mem (f := w) hy
        dsimp only [V] at hV0; omega
      have hS0 : S = 0 := by
        have : S = sumNat xs (fun _ => 0) := sumNat_congr xs _ _ (fun y hy => by rw [hwa y hy]; simp)
        rw [this, sumNat_const, Nat.mul_zero]
      have hP1 : P = 1 := by
        have : P = prodNat xs (fun _ => 1) := prodNat_congr xs _ _ (fun y hy => by rw [hwa y hy]; simp)
        rw [this]
        have h1 : ∀ (M : List α), prodNat M (fun _ => 1) = 1 := fun M => by
          induction M with
          | nil => rfl
          | cons _ t iht => rw [prodNat_cons, Nat.one_mul, iht]
        exact h1 xs
      change (u + V) ^ (u + V) * (a x ^ u * P) ≤ (u * a x + S) ^ (u + V)
      rw [hV0, hS0, hP1, Nat.add_zero, Nat.add_zero, Nat.mul_one, Nat.mul_pow]
      exact Nat.le_refl _
    · have h2 := nat_weighted_am_gm_two u V (V * a x) S
      have hrhs : u * (V * a x) + V * S = V * (u * a x + S) := by grind
      rw [hrhs] at h2
      have hmul : (u + V) ^ (u + V) * (V * a x) ^ u * (V ^ V * P) ≤
                  (u + V) ^ (u + V) * (V * a x) ^ u * S ^ V :=
        Nat.mul_le_mul_left _ ih
      have hchain := Nat.le_trans hmul h2
      rw [Nat.mul_pow, Nat.mul_pow] at hchain
      have hL : (u + V) ^ (u + V) * (V ^ u * a x ^ u) * (V ^ V * P) =
                V ^ (u + V) * ((u + V) ^ (u + V) * (a x ^ u * P)) := by
        rw [Nat.pow_add]; grind
      rw [hL] at hchain
      exact Nat.le_of_mul_le_mul_left hchain (Nat.pow_pos (by omega))

theorem sumNat_filter_nz {α : Type} (L : List α) (w : α → Nat) :
    sumNat (L.filter (fun x => decide (w x ≠ 0))) w = sumNat L w := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons]
    by_cases hx : w x = 0
    · simp only [ne_eq, hx, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [sumNat_cons, hx, Nat.zero_add]; exact ih
    · simp only [ne_eq, hx, not_false_eq_true, decide_true, ↓reduceIte]
      rw [sumNat_cons, sumNat_cons, ih]

theorem sumNat_filter_le {α : Type} (L : List α) (p : α → Bool) (q : α → Nat) :
    sumNat (L.filter p) q ≤ sumNat L q := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases p x
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [sumNat_cons]; omega
    · simp only [↓reduceIte]; rw [sumNat_cons, sumNat_cons]; omega

theorem prodNat_filter_nz_pow {α : Type} (L : List α) (w f : α → Nat) :
    prodNat (L.filter (fun x => decide (w x ≠ 0))) (fun x => f x ^ w x) =
    prodNat L (fun x => f x ^ w x) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons]
    by_cases hx : w x = 0
    · simp only [ne_eq, hx, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [prodNat_cons, hx, Nat.pow_zero, Nat.one_mul]; exact ih
    · simp only [ne_eq, hx, not_false_eq_true, decide_true, ↓reduceIte]
      rw [prodNat_cons, prodNat_cons, ih]

/-- **EXACT ZERO-LOG GIBBS / LOG-SUM INEQUALITY IN PURE `ℕ`:**
    For any two weight functions `w, q : α → Nat` on `L`:
    `(∑ w_i)^(∑ w_i) * ∏ (q_i)^(w_i) ≤ (∑ q_i)^(∑ w_i) * ∏ (w_i)^(w_i)`!
    (Equivalently `D_KL(w/W ‖ q/Q) ≥ 0` with ZERO logarithms and ZERO floats!) -/
theorem zero_log_gibbs_inequality {α : Type} (L : List α) (w q : α → Nat) :
    (sumNat L w) ^ (sumNat L w) * prodNat L (fun x => q x ^ w x) ≤
    (sumNat L q) ^ (sumNat L w) * prodNat L (fun x => w x ^ w x) := by
  let L' := L.filter (fun x => decide (w x ≠ 0))
  have hW_eq : sumNat L' w = sumNat L w := sumNat_filter_nz L w
  have hQ_le : sumNat L' q ≤ sumNat L q := sumNat_filter_le L _ q
  have hPq_eq : prodNat L' (fun x => q x ^ w x) = prodNat L (fun x => q x ^ w x) :=
    prodNat_filter_nz_pow L w q
  have hPw_eq : prodNat L' (fun x => w x ^ w x) = prodNat L (fun x => w x ^ w x) :=
    prodNat_filter_nz_pow L w w
  have hw_pos : ∀ x ∈ L', 0 < w x := by
    intro x hx
    have hmem := (List.mem_filter.mp hx).2
    simp only [ne_eq, decide_eq_true_eq] at hmem
    omega
  let M := prodNat L' w
  have hM_pos : 0 < M := prodNat_pos L' w hw_pos
  let a : α → Nat := fun x => q x * (M / w x)
  have ham := nat_weighted_am_gm_list L' w a
  have hsum_wa : sumNat L' (fun x => w x * a x) = M * sumNat L' q := by
    rw [← sumNat_mul_left]
    refine sumNat_congr L' _ _ (fun x hx => ?_)
    dsimp only [a]
    have hmul_div : w x * (M / w x) = M := Nat.mul_div_cancel' (prodNat_dvd_of_mem L' w hx)
    calc w x * (q x * (M / w x)) = (w x * (M / w x)) * q x := by grind
      _ = M * q x := by rw [hmul_div]
  rw [hsum_wa, Nat.mul_pow] at ham
  have hmul_pw := Nat.mul_le_mul_right (prodNat L' (fun x => w x ^ w x)) ham
  have hL_simp : (sumNat L' w) ^ (sumNat L' w) * prodNat L' (fun x => a x ^ w x) *
                 prodNat L' (fun x => w x ^ w x) =
                 M ^ (sumNat L' w) * ((sumNat L' w) ^ (sumNat L' w) * prodNat L' (fun x => q x ^ w x)) := by
    have hprod_comb : prodNat L' (fun x => a x ^ w x) * prodNat L' (fun x => w x ^ w x) =
                      M ^ (sumNat L' w) * prodNat L' (fun x => q x ^ w x) := by
      rw [← prodNat_mul]
      have heq : prodNat L' (fun x => a x ^ w x * w x ^ w x) =
                 prodNat L' (fun x => M ^ w x * q x ^ w x) := by
        refine prodNat_congr L' _ _ (fun x hx => ?_)
        rw [← Nat.mul_pow, ← Nat.mul_pow]
        congr 1
        dsimp only [a]
        have hmul_div : w x * (M / w x) = M := Nat.mul_div_cancel' (prodNat_dvd_of_mem L' w hx)
        calc q x * (M / w x) * w x = (w x * (M / w x)) * q x := by grind
          _ = M * q x := by rw [hmul_div]
      rw [heq, prodNat_mul, prodNat_const_pow]
    calc (sumNat L' w) ^ (sumNat L' w) * prodNat L' (fun x => a x ^ w x) * prodNat L' (fun x => w x ^ w x)
        = (sumNat L' w) ^ (sumNat L' w) * (prodNat L' (fun x => a x ^ w x) * prodNat L' (fun x => w x ^ w x)) := Nat.mul_assoc ..
      _ = (sumNat L' w) ^ (sumNat L' w) * (M ^ (sumNat L' w) * prodNat L' (fun x => q x ^ w x)) := by rw [hprod_comb]
      _ = M ^ (sumNat L' w) * ((sumNat L' w) ^ (sumNat L' w) * prodNat L' (fun x => q x ^ w x)) := by grind
  rw [hL_simp, Nat.mul_assoc] at hmul_pw
  have hcore := Nat.le_of_mul_le_mul_left hmul_pw (Nat.pow_pos hM_pos)
  rw [hW_eq, hPq_eq, hPw_eq] at hcore
  exact Nat.le_trans hcore (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hQ_le _))

/-! ### Part 4: Primality, Bézout / Modular Inverse, CRT, & Pure-Kernel Hensel Lifting -/

def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem int_natCast_dvd_iff (n : Nat) (z : Int) :
    (n : Int) ∣ z ↔ n ∣ z.natAbs := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q.natAbs, ?_⟩
    have h := congrArg Int.natAbs hq
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h
    exact h
  · rintro ⟨q, hq⟩
    by_cases hz : 0 ≤ z
    · refine ⟨(q : Int), ?_⟩
      have heq : (z.natAbs : Int) = z := Int.natAbs_of_nonneg hz
      rw [← heq, hq, Int.natCast_mul]
    · refine ⟨-(q : Int), ?_⟩
      have heq : (z.natAbs : Int) = -z := by omega
      have hcast : (z.natAbs : Int) = (n : Int) * (q : Int) := by rw [hq, Int.natCast_mul]
      grind

theorem prime_coprime_of_not_dvd {p a : Nat} (hp : IsPrimeNat p) (hnd : ¬ (p ∣ a)) :
    Nat.gcd a p = 1 := by
  have hd : Nat.gcd a p ∣ p := Nat.gcd_dvd_right a p
  rcases hp.2 _ hd with h1 | hp'
  · exact h1
  · exfalso; apply hnd
    have hda : Nat.gcd a p ∣ a := Nat.gcd_dvd_left a p
    rwa [hp'] at hda

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrimeNat p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop : Nat.Coprime p a := by
      rw [Nat.Coprime, Nat.gcd_comm]
      exact prime_coprime_of_not_dvd hp ha
    exact hcop.dvd_of_dvd_mul_left h

theorem prime_dvd_int_mul {p : Nat} {a b : Int} (hp : IsPrimeNat p)
    (h : (p : Int) ∣ a * b) : (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  have hab : p ∣ (a * b).natAbs := (int_natCast_dvd_iff p (a * b)).mp h
  rw [Int.natAbs_mul] at hab
  rcases prime_dvd_mul hp hab with ha | hb
  · exact Or.inl ((int_natCast_dvd_iff p a).mpr ha)
  · exact Or.inr ((int_natCast_dvd_iff p b).mpr hb)

/-- Extended Euclidean algorithm returning `(x, y)` with `x * a + y * b = gcd a b`. -/
def extGcd (a b : Nat) : Int × Int :=
  match b with
  | 0 => (1, 0)
  | k + 1 =>
    let res := extGcd (k + 1) (a % (k + 1))
    (res.2, res.1 - ((a / (k + 1) : Nat) : Int) * res.2)
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.succ_pos k)

theorem extGcd_spec (a b : Nat) :
    (extGcd a b).1 * (a : Int) + (extGcd a b).2 * (b : Int) = (Nat.gcd a b : Int) := by
  match b with
  | 0 => unfold extGcd; simp
  | k + 1 =>
    conv => lhs; unfold extGcd
    dsimp only
    have ih := extGcd_spec (k + 1) (a % (k + 1))
    have hdiv : (a : Int) = ((a / (k + 1) : Nat) : Int) * ((k + 1 : Nat) : Int) + ((a % (k + 1) : Nat) : Int) := by
      have hnat : a = (a / (k + 1)) * (k + 1) + a % (k + 1) := by
        have := Nat.div_add_mod a (k + 1); rw [Nat.mul_comm] at this; omega
      have hcast := congrArg (fun n : Nat => (n : Int)) hnat
      simpa [Int.natCast_add, Int.natCast_mul] using hcast
    have hgcd : Nat.gcd a (k + 1) = Nat.gcd (k + 1) (a % (k + 1)) := by
      rw [Nat.gcd_comm, Nat.gcd_rec]; exact Nat.gcd_comm _ _
    rw [hgcd, ← ih]
    have heq : (extGcd (k + 1) (a % (k + 1))).2 * (a : Int) +
               ((extGcd (k + 1) (a % (k + 1))).1 - ((a / (k + 1) : Nat) : Int) * (extGcd (k + 1) (a % (k + 1))).2) * ((k + 1 : Nat) : Int) =
               (extGcd (k + 1) (a % (k + 1))).1 * ((k + 1 : Nat) : Int) + (extGcd (k + 1) (a % (k + 1))).2 * ((a % (k + 1) : Nat) : Int) := by
      rw [hdiv]; grind
    exact heq
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.succ_pos k)

/-- Exact modular inverse existence for coprime `a` and `m`: `∃ u : Int, (m : Int) ∣ (u * a - 1)`. -/
theorem exists_mod_inv_int {a m : Nat} (hcop : Nat.gcd a m = 1) :
    ∃ u : Int, (m : Int) ∣ (u * (a : Int) - 1) := by
  have hspec := extGcd_spec a m
  rw [hcop] at hspec
  refine ⟨(extGcd a m).1, -(extGcd a m).2, ?_⟩
  grind

/-- Exact modular inverse in `Fin p` for prime `p` and `0 < a < p`. -/
theorem exists_mod_inv_nat {p a : Nat} (hp : IsPrimeNat p) (ha0 : 0 < a) (hap : a < p) :
    ∃ u : Nat, u < p ∧ (u * a) % p = 1 := by
  have hnd : ¬ (p ∣ a) := fun h => by
    have := Nat.le_of_dvd ha0 h; omega
  obtain ⟨ui, ki, hk⟩ := exists_mod_inv_int (prime_coprime_of_not_dvd hp hnd)
  have hp_pos : (0 : Int) < (p : Int) := by have := hp.1; omega
  let u : Nat := (ui % (p : Int)).toNat
  have hu_lt : u < p := by
    have hmod_nn : 0 ≤ ui % (p : Int) := Int.emod_nonneg ui (by omega)
    have hmod_lt : ui % (p : Int) < (p : Int) := Int.emod_lt_of_pos ui hp_pos
    omega
  refine ⟨u, hu_lt, ?_⟩
  have hu_cast : (u : Int) = ui % (p : Int) := Int.toNat_of_nonneg (Int.emod_nonneg ui (by omega))
  have hdvd : (p : Int) ∣ ((u : Int) * (a : Int) - 1) := by
    have hdiff : (p : Int) ∣ ((u : Int) - ui) := by
      rw [hu_cast]
      refine ⟨-(ui / (p : Int)), ?_⟩
      have hdm := Int.mul_ediv_add_emod ui (p : Int); grind
    obtain ⟨q, hq⟩ := hdiff
    refine ⟨q * (a : Int) + ki, ?_⟩
    grind
  obtain ⟨m, hm⟩ := hdvd
  have hmod_int : ((u * a : Nat) : Int) % (p : Int) = 1 % (p : Int) := by
    have heq : ((u * a : Nat) : Int) = 1 + (p : Int) * m := by
      rw [Int.natCast_mul]; omega
    rw [heq, Int.add_mul_emod_self_left]
  have hp2 : 1 < p := by have := hp.1; omega
  have h1mod : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [h1mod] at hmod_int
  have hcast_mod : (((u * a) % p : Nat) : Int) = ((u * a : Nat) : Int) % (p : Int) :=
    Int.natCast_emod (u * a) p
  omega

/-- **PURE-KERNEL CHINESE REMAINDER THEOREM FOR POLYNOMIAL ROOTS:** -/
theorem crt_poly_root {f : Int → Int}
    (hcong : ∀ d x y : Int, d ∣ (x - y) → d ∣ (f x - f y))
    {m1 m2 : Nat} (hcop : Nat.gcd m1 m2 = 1)
    {r1 r2 : Int} (h1 : (m1 : Int) ∣ f r1) (h2 : (m2 : Int) ∣ f r2) :
    ∃ r : Int, ((m1 * m2 : Nat) : Int) ∣ f r := by
  obtain ⟨u, v, huv⟩ := exists_mod_inv_int hcop
  let r : Int := r1 + (r2 - r1) * u * (m1 : Int)
  refine ⟨r, ?_⟩
  have hm1_diff : (m1 : Int) ∣ (r - r1) := ⟨(r2 - r1) * u, by dsimp only [r]; grind⟩
  have hm2_diff : (m2 : Int) ∣ (r - r2) := ⟨(r2 - r1) * v, by dsimp only [r]; grind⟩
  have hf1 : (m1 : Int) ∣ f r := by
    obtain ⟨q1, hq1⟩ := hcong (m1 : Int) r r1 hm1_diff
    obtain ⟨q2, hq2⟩ := h1
    exact ⟨q1 + q2, by grind⟩
  have hf2 : (m2 : Int) ∣ f r := by
    obtain ⟨q1, hq1⟩ := hcong (m2 : Int) r r2 hm2_diff
    obtain ⟨q2, hq2⟩ := h2
    exact ⟨q1 + q2, by grind⟩
  have ha1 : m1 ∣ (f r).natAbs := (int_natCast_dvd_iff m1 (f r)).mp hf1
  have ha2 : m2 ∣ (f r).natAbs := (int_natCast_dvd_iff m2 (f r)).mp hf2
  have ha12 : m1 * m2 ∣ (f r).natAbs := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop ha1 ha2
  exact (int_natCast_dvd_iff (m1 * m2) (f r)).mpr ha12

/-- **PURE-KERNEL HENSEL LIFTING LEMMA FOR QUADRATIC POLYNOMIALS `y^2 - c` (ODD PRIMES, ALL `p^k`):** -/
theorem hensel_lift_odd_prime_quad (p c : Nat) (hp : IsPrimeNat p) (hp_odd : p ≠ 2)
    (r0 : Int) (hr0 : (p : Int) ∣ (r0 * r0 - (c : Int))) (hnd : ¬ ((p : Int) ∣ r0)) :
    ∀ k : Nat, 1 ≤ k → ∃ r : Int, ((p ^ k : Nat) : Int) ∣ (r * r - (c : Int)) ∧ ¬ ((p : Int) ∣ r) := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => exact ⟨r0, by simpa using hr0, hnd⟩
    | succ j =>
      obtain ⟨r, hr, hr_nd⟩ := ih (by omega)
      have h2r_nd : ¬ ((p : Int) ∣ (2 * r)) := fun h => by
        rcases prime_dvd_int_mul hp h with h2 | hr'
        · have h2n : p ∣ 2 := (int_natCast_dvd_iff p 2).mp h2
          have := Nat.le_of_dvd (by decide) h2n
          have := hp.1; omega
        · exact hr_nd hr'
      have h2r_nat_nd : ¬ (p ∣ (2 * r).natAbs) := fun h => h2r_nd ((int_natCast_dvd_iff p (2 * r)).mpr h)
      have hcop := prime_coprime_of_not_dvd hp h2r_nat_nd
      obtain ⟨u, v, huv⟩ := exists_mod_inv_int hcop
      have hinv : ∃ w : Int, (p : Int) ∣ (w * (2 * r) - 1) := by
        by_cases hpos : 0 ≤ 2 * r
        · refine ⟨u, v, ?_⟩
          have heq : ((2 * r).natAbs : Int) = 2 * r := Int.natAbs_of_nonneg hpos
          rw [← heq]; exact huv
        · refine ⟨-u, v, ?_⟩
          have heq : ((2 * r).natAbs : Int) = -(2 * r) := by omega
          have h1 : (-u) * (2 * r) - 1 = u * ((2 * r).natAbs : Int) - 1 := by rw [heq]; grind
          rw [h1]; exact huv
      obtain ⟨w, kw, hwk⟩ := hinv
      obtain ⟨q, hq⟩ := hr
      let t : Int := -q * w
      let r' : Int := r + t * ((p ^ (j + 1) : Nat) : Int)
      refine ⟨r', ?_, ?_⟩
      · have hsq : r' * r' - (c : Int) =
            ((p ^ (j + 1) : Nat) : Int) * (q + 2 * r * t + t * t * ((p ^ (j + 1) : Nat) : Int)) := by
          dsimp only [r']
          have : r * r - (c : Int) = ((p ^ (j + 1) : Nat) : Int) * q := hq
          grind
        have hmid : (p : Int) ∣ (q + 2 * r * t) := ⟨-q * kw, by dsimp only [t]; grind⟩
        have htail : (p : Int) ∣ (t * t * ((p ^ (j + 1) : Nat) : Int)) := by
          refine ⟨t * t * ((p ^ j : Nat) : Int), ?_⟩
          rw [Nat.pow_succ, Int.natCast_mul]; grind
        obtain ⟨a1, ha1⟩ := hmid
        obtain ⟨a2, ha2⟩ := htail
        refine ⟨a1 + a2, ?_⟩
        rw [hsq, Nat.pow_succ, Int.natCast_mul]; grind
      · intro hpr'
        apply hr_nd
        obtain ⟨a1, ha1⟩ := hpr'
        refine ⟨a1 - t * ((p ^ j : Nat) : Int), ?_⟩
        dsimp only [r'] at ha1
        rw [Nat.pow_succ, Int.natCast_mul] at ha1; grind

/-- **PURE-KERNEL 2-ADIC HENSEL LIFTING FOR `y^2 - c` (`c ≡ 1 mod 8`, ALL `2^k`, ALL `k ≥ 1`):** -/
theorem hensel_lift_two_adic_quad (c : Nat) (hc : c % 8 = 1) :
    ∀ k : Nat, 1 ≤ k → ∃ r : Int, ((2 ^ k : Nat) : Int) ∣ (r * r - (c : Int)) ∧ r % 2 = 1 := by
  have hge3 : ∀ m : Nat, ∃ r : Int, ((2 ^ (m + 3) : Nat) : Int) ∣ (r * r - (c : Int)) ∧ r % 2 = 1 := by
    intro m
    induction m with
    | zero =>
      refine ⟨1, ?_, by decide⟩
      refine ⟨-((c / 8 : Nat) : Int), ?_⟩
      have hdiv := Nat.div_add_mod c 8
      omega
    | succ j ih =>
      obtain ⟨r, ⟨q, hq⟩, hodd⟩ := ih
      let b : Int := q % 2
      let r' : Int := r + b * ((2 ^ (j + 2) : Nat) : Int)
      have hq_even : (2 : Int) ∣ (q + r * b) := by
        have hb : b = 0 ∨ b = 1 := by
          dsimp only [b]
          have h1 := Int.emod_nonneg q (by decide : (2 : Int) ≠ 0)
          have h2 := Int.emod_lt_of_pos q (by decide : (0 : Int) < 2)
          omega
        rcases hb with hb0 | hb1
        · have hq2 : q = 2 * (q / 2) := by
            have := Int.mul_ediv_add_emod q 2; dsimp only [b] at hb0; omega
          exact ⟨q / 2, by rw [hb0]; omega⟩
        · have hq2 : q = 2 * (q / 2) + 1 := by
            have := Int.mul_ediv_add_emod q 2; dsimp only [b] at hb1; omega
          have hr2 : r = 2 * (r / 2) + 1 := by
            have := Int.mul_ediv_add_emod r 2; omega
          exact ⟨q / 2 + r / 2 + 1, by rw [hb1]; omega⟩
      obtain ⟨u, hu⟩ := hq_even
      refine ⟨r', ?_, ?_⟩
      · have hsq : r' * r' - (c : Int) =
            ((2 ^ (j + 3) : Nat) : Int) * (q + r * b) +
            b * b * ((2 ^ (2 * j + 4) : Nat) : Int) := by
          dsimp only [r']
          have hp3 : ((2 ^ (j + 3) : Nat) : Int) = 2 * ((2 ^ (j + 2) : Nat) : Int) := by
            rw [Nat.pow_succ, Int.natCast_mul]; grind
          have hp4 : ((2 ^ (2 * j + 4) : Nat) : Int) =
                     ((2 ^ (j + 2) : Nat) : Int) * ((2 ^ (j + 2) : Nat) : Int) := by
            have : 2 * j + 4 = (j + 2) + (j + 2) := by omega
            rw [this, Nat.pow_add, Int.natCast_mul]
          rw [hp4]
          have h1 : r * r - (c : Int) = ((2 ^ (j + 3) : Nat) : Int) * q := hq
          grind
        have htail : ((2 ^ (j + 4) : Nat) : Int) ∣ (b * b * ((2 ^ (2 * j + 4) : Nat) : Int)) := by
          refine ⟨b * b * ((2 ^ j : Nat) : Int), ?_⟩
          have : 2 * j + 4 = (j + 4) + j := by omega
          rw [this, Nat.pow_add, Int.natCast_mul]; grind
        obtain ⟨v, hv⟩ := htail
        refine ⟨u + v, ?_⟩
        have hp_step : ((2 ^ (j + 4) : Nat) : Int) = ((2 ^ (j + 3) : Nat) : Int) * 2 := by
          rw [Nat.pow_succ, Int.natCast_mul]; rfl
        rw [hsq, hu, hv, hp_step]; grind
      · dsimp only [r']
        have heven : ((2 ^ (j + 2) : Nat) : Int) = 2 * ((2 ^ (j + 1) : Nat) : Int) := by
          rw [Nat.pow_succ, Int.natCast_mul]; grind
        rw [heven]
        have : (r + b * (2 * ((2 ^ (j + 1) : Nat) : Int))) % 2 = r % 2 := by
          have heq : r + b * (2 * ((2 ^ (j + 1) : Nat) : Int)) =
                     r + 2 * (b * ((2 ^ (j + 1) : Nat) : Int)) := by grind
          rw [heq, Int.add_mul_emod_self_left]
        rw [this, hodd]
  intro k hk
  by_cases hk3 : 3 ≤ k
  · obtain ⟨r, hr, hodd⟩ := hge3 (k - 3)
    have hkeq : (k - 3) + 3 = k := by omega
    rw [hkeq] at hr
    exact ⟨r, hr, hodd⟩
  · obtain ⟨r, ⟨q, hq⟩, hodd⟩ := hge3 0
    refine ⟨r, ?_, hodd⟩
    have hle : k = 1 ∨ k = 2 := by omega
    rcases hle with rfl | rfl
    · exact ⟨4 * q, by simp only [Nat.pow_one] at *; grind⟩
    · exact ⟨2 * q, by grind⟩

end Wave4Singularities.Core
