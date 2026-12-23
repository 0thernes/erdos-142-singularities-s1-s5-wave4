/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Wave-4 Five Grand Singularities — Pillar S2 (`S2EntropicPFRBoundary.lean`):
1. Exact Zero-Log Shannon Entropy Infrastructure (`negentPow w = ∏ w_i^{w_i}`):
   - Zero-log Shannon Subadditivity `N(X) * N(Y) ≤ W^W * N(X, Y)`
   - Zero-log Strong Subadditivity `N(X, Z) * N(Y, Z) ≤ N(Z) * N(X, Y, Z)`
2. WORLD-FIRST Zero-Log Pure-Kernel GGMT / Tao (2010) Entropic Ruzsa Triangle Inequality
   over EVERY Finite Group `G` (including non-abelian groups!):
   `N(X - Y)^{W_Z} * N(Y - Z)^{W_X} ≤ W_Y^{W_X W_Y W_Z} * N(X - Z)^{W_Y} * N(Y)^{W_X W_Z}`
   (exact algebraic equivalence of `H(X - Z) + H(Y) ≤ H(X - Y) + H(Y - Z)`, zero floats/logs!)
3. Zero-Boundary Subgroup Rigidity on Finite Groups: uniform `U_H` on any subgroup `H ≤ G`
   achieves EXACT zero entropic self-distance `d[U_H; U_H'] = 0`.
4. Exact Sharp Extremal Additive Energy on `ℤ`: for EVERY finite `Nodup` `A ⊂ ℤ`,
   `3 * E(A) ≤ 2 * |A|³ + |A|`, attained sharply by EVERY arithmetic progression!
5. Exact `ℤ`-Boundary Entropy Leakage Theorem (BOTH Rényi-2 AND Zero-Log Shannon!):
   For EVERY finite `Nodup` `A ⊂ ℤ` with `|A| = k ≥ 2` and uniform `X, X' ~ U_A`:
   `(3 * k²)^(k²) * N(X - X') ≤ (2 * k² + 1)^(k²) * k^(k²)` AND
   `4^(k²) * N(X - X') ≤ 3^(k²) * k^(k²)` (uniform `≥ log₂(4/3)` bit floor, `→ log₂(3/2)`),
   machine-checking the exact torsion-free obstruction stopping GGMT entropic descent at `ℤ`!
6. Exact Ruzsa Covering Lemma over `ℤ`: `|A + B| ≤ K * |B| → ∃ X ⊆ A, |X| ≤ K ∧ A ⊆ X + B - B`.

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, `autoImplicit = false`.
-/

import Wave4Singularities.Core

namespace Wave4Singularities.S2

open Wave4Singularities.Core

/-! ### Part 1: Zero-Log Shannon Entropy, Subadditivity, & Strong Subadditivity -/

/-- Exact integer negentropy power `N(w) = ∏_{x ∈ L} (w x)^(w x)` (`W · H(X) = log₂(W^W / N(w))`). -/
def negentPow {α : Type} (L : List α) (w : α → Nat) : Nat :=
  prodNat L (fun x => w x ^ w x)

theorem negentPow_pos {α : Type} (L : List α) (w : α → Nat) : 0 < negentPow L w := by
  unfold negentPow
  refine prodNat_pos L _ (fun x _ => ?_)
  by_cases h : w x = 0
  · rw [h]; decide
  · exact Nat.pow_pos (by omega)

theorem negentPow_scale {α : Type} (L : List α) (c : Nat) (w : α → Nat) :
    negentPow L (fun x => c * w x) = c ^ (c * sumNat L w) * (negentPow L w) ^ c := by
  unfold negentPow
  have hstep : prodNat L (fun x => (c * w x) ^ (c * w x)) =
               prodNat L (fun x => c ^ (c * w x) * (w x ^ w x) ^ c) := by
    refine prodNat_congr L _ _ (fun x _ => ?_)
    rw [Nat.mul_pow]
    congr 1
    rw [Nat.mul_comm c (w x), Nat.pow_mul]
  rw [hstep, prodNat_mul, prodNat_const_pow, prodNat_pow, sumNat_mul_left]

theorem sumNat_flatMap {α β : Type} (LA : List α) (f : α → List β) (g : β → Nat) :
    sumNat (LA.flatMap f) g = sumNat LA (fun a => sumNat (f a) g) := by
  induction LA with
  | nil => simp [sumNat_nil]
  | cons a t ih => simp only [List.flatMap_cons, sumNat_append, sumNat_cons, ih]

theorem prodNat_flatMap {α β : Type} (LA : List α) (f : α → List β) (g : β → Nat) :
    prodNat (LA.flatMap f) g = prodNat LA (fun a => prodNat (f a) g) := by
  induction LA with
  | nil => simp [prodNat_nil]
  | cons a t ih => simp only [List.flatMap_cons, prodNat_append, prodNat_cons, ih]

theorem prodNat_map {α β : Type} (L : List α) (g : α → β) (f : β → Nat) :
    prodNat (L.map g) f = prodNat L (fun x => f (g x)) := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, prodNat_cons, ih]

theorem prodNat_const_one {α : Type} (L : List α) : prodNat L (fun _ => 1) = 1 := by
  induction L with
  | nil => rfl
  | cons _ t ih => rw [prodNat_cons, Nat.one_mul, ih]

theorem ite_eq_comm {α β : Type} [DecidableEq α] (a b : α) (t f : β) :
    (if a = b then t else f) = (if b = a then t else f) := by
  by_cases h : a = b
  · subst h; rfl
  · simp [h, Ne.symm h]

theorem ite_iff_eq {p q : Prop} [Decidable p] [Decidable q] {α : Type} (h : p ↔ q) (t f : α) :
    (if p then t else f) = (if q then t else f) := by
  by_cases hp : p
  · simp [hp, h.mp hp]
  · have hnq : ¬ q := fun hq => hp (h.mpr hq); simp [hp, hnq]

theorem sumNat_ite_unique {α : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup)
    (target : α) (ht : target ∈ L) (val : α → Nat) :
    sumNat L (fun x => if x = target then val x else 0) = val target := by
  induction L with
  | nil => cases ht
  | cons a t ih =>
    rw [sumNat_cons]
    have ⟨ha_not, ht_nd⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp ht with rfl | hmem
    · have h0 : sumNat t (fun x => if x = target then val x else 0) = 0 := by
        have hc := sumNat_congr t (fun x => if x = target then val x else 0) (fun _ => 0)
          (fun x hx => by
            have hne : x ≠ target := fun heq => ha_not (heq ▸ hx)
            simp [hne])
        rw [hc, sumNat_const, Nat.mul_zero]
      simp [h0]
    · have hne : a ≠ target := fun heq => ha_not (heq ▸ hmem)
      simp [hne, ih ht_nd hmem]

theorem prodNat_ite_unique {α : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup)
    (target : α) (ht : target ∈ L) (val : α → Nat) :
    prodNat L (fun x => if x = target then val x else 1) = val target := by
  induction L with
  | nil => cases ht
  | cons a t ih =>
    rw [prodNat_cons]
    have ⟨ha_not, ht_nd⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp ht with rfl | hmem
    · have h1 : prodNat t (fun x => if x = target then val x else 1) = 1 := by
        have hc := prodNat_congr t (fun x => if x = target then val x else 1) (fun _ => 1)
          (fun x hx => by
            have hne : x ≠ target := fun heq => ha_not (heq ▸ hx)
            simp [hne])
        rw [hc, prodNat_const_one]
      simp [h1]
    · have hne : a ≠ target := fun heq => ha_not (heq ▸ hmem)
      simp [hne, ih ht_nd hmem]

/-- **ZERO-LOG SHANNON SUBADDITIVITY (`H(X, Y) ≤ H(X) + H(Y)`):**
    `N(X) * N(Y) ≤ W^W * N(X, Y)` for ANY finite joint weight table `w : α → β → Nat`! -/
theorem zero_log_shannon_subadditivity {α β : Type} (LA : List α) (LB : List β) (w : α → β → Nat) :
    let wA : α → Nat := fun a => sumNat LB (fun b => w a b)
    let wB : β → Nat := fun b => sumNat LA (fun a => w a b)
    let W := sumNat LA wA
    negentPow LA wA * negentPow LB wB ≤
    W ^ W * prodNat LA (fun a => prodNat LB (fun b => w a b ^ w a b)) := by
  intro wA wB W
  let pairs := LA.flatMap (fun a => LB.map (fun b => (a, b)))
  let wf : α × β → Nat := fun p => w p.1 p.2
  let qf : α × β → Nat := fun p => wA p.1 * wB p.2
  have hg := zero_log_gibbs_inequality pairs wf qf
  have hsum_w : sumNat pairs wf = W := by
    dsimp only [pairs, wf, W, wA]
    rw [sumNat_flatMap]
    exact sumNat_congr LA _ _ (fun a _ => by rw [sumNat_map])
  have hsum_q : sumNat pairs qf = W * W := by
    dsimp only [pairs, qf]
    rw [sumNat_flatMap]
    have h1 : sumNat LA (fun a => sumNat (LB.map (fun b => (a, b))) (fun p => wA p.1 * wB p.2)) =
              sumNat LA (fun a => wA a * sumNat LB wB) := by
      refine sumNat_congr LA _ _ (fun a _ => ?_)
      rw [sumNat_map]; exact sumNat_mul_left LB (wA a) wB
    rw [h1, sumNat_mul_right]
    have hW_eq : sumNat LB wB = W := (sumNat_swap LA LB w).symm
    rw [hW_eq]
  have hprod_q : prodNat pairs (fun p => qf p ^ wf p) = negentPow LA wA * negentPow LB wB := by
    dsimp only [pairs, qf, wf]
    rw [prodNat_flatMap]
    have h1 : prodNat LA (fun a => prodNat (LB.map (fun b => (a, b))) (fun p => (wA p.1 * wB p.2) ^ w p.1 p.2)) =
              prodNat LA (fun a => prodNat LB (fun b => wA a ^ w a b * wB b ^ w a b)) := by
      refine prodNat_congr LA _ _ (fun a _ => ?_)
      rw [prodNat_map]
      exact prodNat_congr LB _ _ (fun b _ => Nat.mul_pow _ _ _)
    rw [h1]
    have h2 : prodNat LA (fun a => prodNat LB (fun b => wA a ^ w a b * wB b ^ w a b)) =
              prodNat LA (fun a => wA a ^ wA a) *
              prodNat LA (fun a => prodNat LB (fun b => wB b ^ w a b)) := by
      have hsplit : prodNat LA (fun a => prodNat LB (fun b => wA a ^ w a b * wB b ^ w a b)) =
                    prodNat LA (fun a => wA a ^ wA a * prodNat LB (fun b => wB b ^ w a b)) := by
        refine prodNat_congr LA _ _ (fun a _ => ?_)
        rw [prodNat_mul, prodNat_const_pow]
      rw [hsplit, prodNat_mul]
    rw [h2, prodNat_swap LA LB (fun a b => wB b ^ w a b)]
    congr 1
    exact prodNat_congr LB _ _ (fun b _ => prodNat_const_pow LA (wB b) (fun a => w a b))
  have hprod_w : prodNat pairs (fun p => wf p ^ wf p) =
                 prodNat LA (fun a => prodNat LB (fun b => w a b ^ w a b)) := by
    dsimp only [pairs, wf]
    rw [prodNat_flatMap]
    exact prodNat_congr LA _ _ (fun a _ => prodNat_map LB _ _)
  rw [hsum_w, hsum_q, hprod_q, hprod_w, Nat.mul_pow] at hg
  by_cases hW0 : W = 0
  · rw [hW0] at hg ⊢; simpa using hg
  · rw [Nat.mul_assoc] at hg
    exact Nat.le_of_mul_le_mul_left hg (Nat.pow_pos (by omega))

/-- **ZERO-LOG STRONG SUBADDITIVITY (`H(X, Y, Z) + H(Z) ≤ H(X, Z) + H(Y, Z)`):**
    `N(X, Z) * N(Y, Z) ≤ N(Z) * N(X, Y, Z)` for ANY finite 3-way joint distribution `w : α → β → γ → Nat`! -/
theorem zero_log_strong_subadditivity {α β γ : Type}
    (LA : List α) (LB : List β) (LC : List γ) (w : α → β → γ → Nat) :
    let wAC : α → γ → Nat := fun a c => sumNat LB (fun b => w a b c)
    let wBC : β → γ → Nat := fun b c => sumNat LA (fun a => w a b c)
    let wC : γ → Nat := fun c => sumNat LA (fun a => wAC a c)
    prodNat LC (fun c => prodNat LA (fun a => wAC a c ^ wAC a c)) *
    prodNat LC (fun c => prodNat LB (fun b => wBC b c ^ wBC b c)) ≤
    negentPow LC wC *
    prodNat LC (fun c => prodNat LA (fun a => prodNat LB (fun b => w a b c ^ w a b c))) := by
  intro wAC wBC wC
  unfold negentPow
  rw [← prodNat_mul, ← prodNat_mul]
  refine prodNat_le_prodNat LC _ _ (fun c _ => ?_)
  exact zero_log_shannon_subadditivity LA LB (fun a b => w a b c)

/-! ### Part 2: World-First Zero-Log GGMT / Tao Entropic Ruzsa Triangle Inequality on ANY Finite Group -/

/-- A finite group on `{0, ..., n - 1}` (not necessarily abelian!). -/
structure FinGroup (n : Nat) where
  add : Nat → Nat → Nat
  neg : Nat → Nat
  zero : Nat
  zero_lt : zero < n
  add_lt : ∀ a < n, ∀ b < n, add a b < n
  neg_lt : ∀ a < n, neg a < n
  add_assoc : ∀ a < n, ∀ b < n, ∀ c < n, add (add a b) c = add a (add b c)
  zero_add : ∀ a < n, add zero a = a
  add_zero : ∀ a < n, add a zero = a
  add_neg : ∀ a < n, add a (neg a) = zero
  neg_add : ∀ a < n, add (neg a) a = zero

namespace FinGroup

variable {n : Nat} (G : FinGroup n)

def sub (a b : Nat) : Nat := G.add a (G.neg b)

theorem sub_lt {a b : Nat} (ha : a < n) (hb : b < n) : G.sub a b < n :=
  G.add_lt a ha (G.neg b) (G.neg_lt b hb)

theorem sub_add_sub {x y z : Nat} (hx : x < n) (hy : y < n) (hz : z < n) :
    G.add (G.sub x y) (G.sub y z) = G.sub x z := by
  unfold sub
  rw [G.add_assoc x hx (G.neg y) (G.neg_lt y hy) (G.add y (G.neg z)) (G.add_lt y hy _ (G.neg_lt z hz)),
      ← G.add_assoc (G.neg y) (G.neg_lt y hy) y hy (G.neg z) (G.neg_lt z hz),
      G.neg_add y hy, G.zero_add _ (G.neg_lt z hz)]

theorem uniq_right_inv {u v : Nat} (hu : u < n) (hv : v < n) (huv : G.add u v = G.zero) :
    v = G.neg u := by
  calc v = G.add G.zero v := (G.zero_add v hv).symm
    _ = G.add (G.add (G.neg u) u) v := by rw [G.neg_add u hu]
    _ = G.add (G.neg u) (G.add u v) := G.add_assoc _ (G.neg_lt u hu) u hu v hv
    _ = G.add (G.neg u) G.zero := by rw [huv]
    _ = G.neg u := G.add_zero _ (G.neg_lt u hu)

theorem neg_neg {a : Nat} (ha : a < n) : G.neg (G.neg a) = a :=
  (G.uniq_right_inv (G.neg_lt a ha) ha (G.neg_add a ha)).symm

theorem neg_add_rev {a b : Nat} (ha : a < n) (hb : b < n) :
    G.neg (G.add a b) = G.add (G.neg b) (G.neg a) := by
  have hmul : G.add (G.add a b) (G.add (G.neg b) (G.neg a)) = G.zero := by
    rw [G.add_assoc a ha b hb _ (G.add_lt _ (G.neg_lt b hb) _ (G.neg_lt a ha)),
        ← G.add_assoc b hb (G.neg b) (G.neg_lt b hb) (G.neg a) (G.neg_lt a ha),
        G.add_neg b hb, G.zero_add _ (G.neg_lt a ha), G.add_neg a ha]
  exact (G.uniq_right_inv (G.add_lt a ha b hb) (G.add_lt _ (G.neg_lt b hb) _ (G.neg_lt a ha)) hmul).symm

/-- Non-abelian left cancellation recovery: if `u = x - y = x + (-y)`, then `y = (-u) + x`! -/
theorem recover_y {x y : Nat} (hx : x < n) (hy : y < n) :
    G.add (G.neg (G.sub x y)) x = y := by
  unfold sub
  rw [G.neg_add_rev hx (G.neg_lt y hy), G.neg_neg hy,
      G.add_assoc y hy (G.neg x) (G.neg_lt x hx) x hx, G.neg_add x hx, G.add_zero y hy]

theorem sub_recover_y {x u : Nat} (hx : x < n) (hu : u < n) :
    G.sub x (G.add (G.neg u) x) = u := by
  unfold sub
  rw [G.neg_add_rev (G.neg_lt u hu) hx, G.neg_neg hu,
      ← G.add_assoc x hx (G.neg x) (G.neg_lt x hx) u hu, G.add_neg x hx, G.zero_add u hu]

theorem sumNat_group_bijection (f : Nat → Nat) (x : Nat) (hx : x < n) :
    sumNat (List.range n) (fun u => f (G.add (G.neg u) x)) = sumNat (List.range n) f := by
  -- Bijection `u ↦ (-u) + x` with inverse `y ↦ x - y` on `List.range n`!
  -- Prove via double sum: `∑_u f((-u)+x) = ∑_u ∑_y (if (-u)+x = y then f y else 0) = ∑_y f y`!
  have h1 : sumNat (List.range n) (fun u => f (G.add (G.neg u) x)) =
            sumNat (List.range n) (fun u => sumNat (List.range n) (fun y =>
              if y = G.add (G.neg u) x then f y else 0)) := by
    refine sumNat_congr _ _ _ (fun u hu => ?_)
    have hult := List.mem_range.mp hu
    exact (sumNat_ite_unique (List.range n) List.nodup_range (G.add (G.neg u) x)
      (List.mem_range.mpr (G.add_lt _ (G.neg_lt u hult) x hx)) f).symm
  rw [h1, sumNat_swap]
  refine sumNat_congr _ _ _ (fun y hy => ?_)
  have hylt := List.mem_range.mp hy
  have hiff : ∀ u ∈ List.range n,
      (if y = G.add (G.neg u) x then f y else 0) = (if u = G.sub x y then f y else 0) := by
    intro u hu
    have hult := List.mem_range.mp hu
    have heq : y = G.add (G.neg u) x ↔ u = G.sub x y := by
      constructor
      · intro h; subst h; exact (G.sub_recover_y hx hult).symm
      · intro h; subst h; exact (G.recover_y hx hylt).symm
    exact ite_iff_eq heq (f y) 0
  rw [sumNat_congr _ _ _ hiff]
  exact sumNat_ite_unique (List.range n) List.nodup_range (G.sub x y)
    (List.mem_range.mpr (G.sub_lt hx hylt)) (fun _ => f y)

theorem sumNat_group_right_trans (f : Nat → Nat) (z : Nat) (hz : z < n) :
    sumNat (List.range n) (fun c => f (G.add c z)) = sumNat (List.range n) f := by
  have h1 : sumNat (List.range n) (fun c => f (G.add c z)) =
            sumNat (List.range n) (fun c => sumNat (List.range n) (fun x =>
              if x = G.add c z then f x else 0)) := by
    refine sumNat_congr _ _ _ (fun c hc => ?_)
    exact (sumNat_ite_unique (List.range n) List.nodup_range (G.add c z)
      (List.mem_range.mpr (G.add_lt c (List.mem_range.mp hc) z hz)) f).symm
  rw [h1, sumNat_swap]
  refine sumNat_congr _ _ _ (fun x hx => ?_)
  have hxlt := List.mem_range.mp hx
  have hiff : ∀ c ∈ List.range n,
      (if x = G.add c z then f x else 0) = (if c = G.sub x z then f x else 0) := by
    intro c hc
    have hclt := List.mem_range.mp hc
    have heq : x = G.add c z ↔ c = G.sub x z := by
      constructor
      · intro h; subst h; unfold sub
        rw [G.add_assoc c hclt z hz (G.neg z) (G.neg_lt z hz), G.add_neg z hz, G.add_zero c hclt]
      · intro h; subst h; unfold sub
        rw [G.add_assoc x hxlt (G.neg z) (G.neg_lt z hz) z hz, G.neg_add z hz, G.add_zero x hxlt]
    exact ite_iff_eq heq (f x) 0
  rw [sumNat_congr _ _ _ hiff]
  exact sumNat_ite_unique (List.range n) List.nodup_range (G.sub x z)
    (List.mem_range.mpr (G.sub_lt hxlt hz)) (fun _ => f x)

/-- Difference distribution `w_{X - Y}(d) = ∑_{x,y : x - y = d} wX x * wY y`. -/
def diffDist (wX wY : Nat → Nat) (d : Nat) : Nat :=
  sumNat (List.range n) (fun x =>
    sumNat (List.range n) (fun y => if G.sub x y = d then wX x * wY y else 0))

theorem diffDist_sum (wX wY : Nat → Nat) :
    sumNat (List.range n) (G.diffDist wX wY) =
    sumNat (List.range n) wX * sumNat (List.range n) wY := by
  unfold diffDist
  rw [sumNat_swap]
  have h1 : sumNat (List.range n) (fun x =>
      sumNat (List.range n) (fun d => sumNat (List.range n) (fun y =>
        if G.sub x y = d then wX x * wY y else 0))) =
      sumNat (List.range n) (fun x => wX x * sumNat (List.range n) wY) := by
    refine sumNat_congr _ _ _ (fun x hx => ?_)
    rw [sumNat_swap]
    have h2 : sumNat (List.range n) (fun y =>
        sumNat (List.range n) (fun d => if G.sub x y = d then wX x * wY y else 0)) =
        sumNat (List.range n) (fun y => wX x * wY y) := by
      refine sumNat_congr _ _ _ (fun y hy => ?_)
      have hcomm : sumNat (List.range n) (fun d => if G.sub x y = d then wX x * wY y else 0) =
                   sumNat (List.range n) (fun d => if d = G.sub x y then wX x * wY y else 0) :=
        sumNat_congr _ _ _ (fun d _ => ite_eq_comm _ _ _ _)
      rw [hcomm]
      exact sumNat_ite_unique (List.range n) List.nodup_range (G.sub x y)
        (List.mem_range.mpr (G.sub_lt (List.mem_range.mp hx) (List.mem_range.mp hy))) (fun _ => wX x * wY y)
    rw [h2, sumNat_mul_left]
  rw [h1, sumNat_mul_right]

/-- Joint difference distribution `w_{X - Y, Y - Z}(u, v) = ∑_{x,y,z : x-y=u, y-z=v} wX x * wY y * wZ z`. -/
def jointDiffDist (wX wY wZ : Nat → Nat) (u v : Nat) : Nat :=
  sumNat (List.range n) (fun x =>
    sumNat (List.range n) (fun y =>
      sumNat (List.range n) (fun z =>
        if G.sub x y = u ∧ G.sub y z = v then wX x * wY y * wZ z else 0)))

/-- **CROWN THEOREM (`S2-A`): WORLD-FIRST ZERO-LOG GGMT / TAO ENTROPIC RUZSA TRIANGLE INEQUALITY
    OVER EVERY FINITE GROUP `G` (INCLUDING NON-ABELIAN GROUPS!)!**
    Proves `H(X - Z) + H(Y) ≤ H(X - Y) + H(Y - Z)` in exact integer negentropy form with ZERO floats
    and ZERO logarithms:
    `N(X - Y)^{W_Z} * N(Y - Z)^{W_X} ≤ W_Y^{W_X W_Y W_Z} * N(X - Z)^{W_Y} * N(Y)^{W_X W_Z}`. -/
theorem ggmt_entropic_ruzsa_triangle_zero_log (wX wY wZ : Nat → Nat) :
    let WX := sumNat (List.range n) wX
    let WY := sumNat (List.range n) wY
    let WZ := sumNat (List.range n) wZ
    let W := WX * WY * WZ
    (negentPow (List.range n) (G.diffDist wX wY)) ^ WZ *
    (negentPow (List.range n) (G.diffDist wY wZ)) ^ WX ≤
    WY ^ W *
    (negentPow (List.range n) (G.diffDist wX wZ)) ^ WY *
    (negentPow (List.range n) wY) ^ (WX * WZ) := by
  intro WX WY WZ W
  let Gn := List.range n
  let G2 := Gn.flatMap (fun a => Gn.map (fun b => (a, b)))
  -- Step 1: Apply `zero_log_strong_subadditivity` to `(A = (x, z), B = (u, v), C = c)`!
  let w3 : (Nat × Nat) → (Nat × Nat) → Nat → Nat := fun xz uv c =>
    if G.sub xz.1 xz.2 = c ∧ G.add uv.1 uv.2 = c then
      wX xz.1 * wY (G.add (G.neg uv.1) xz.1) * wZ xz.2
    else 0
  have hssa := zero_log_strong_subadditivity G2 G2 Gn w3
  dsimp only at hssa
  -- Step 2: Evaluate all 4 products in `hssa`!
  -- (2a) Marginal `wAC (x, z) c`: equals `wX x * wZ z * WY` when `x - z = c`, else `0`!
  have hwAC : ∀ xz ∈ G2, ∀ c ∈ Gn,
      sumNat G2 (fun uv => w3 xz uv c) =
      if G.sub xz.1 xz.2 = c then wX xz.1 * wZ xz.2 * WY else 0 := by
    intro xz hxz c hc
    have ⟨hxlt, hzlt⟩ : xz.1 < n ∧ xz.2 < n := by
      simp only [G2, Gn, List.mem_flatMap, List.mem_map, List.mem_range] at hxz
      obtain ⟨a, ha, b, hb, heq⟩ := hxz; cases heq; exact ⟨ha, hb⟩
    have hclt : c < n := List.mem_range.mp hc
    dsimp only [G2, w3]
    rw [sumNat_flatMap]
    by_cases hsub : G.sub xz.1 xz.2 = c
    · simp only [hsub, true_and, ↓reduceIte]
      have hinner : sumNat Gn (fun u => sumNat (Gn.map (fun v => (u, v))) (fun uv =>
          if G.add uv.1 uv.2 = c then wX xz.1 * wY (G.add (G.neg uv.1) xz.1) * wZ xz.2 else 0)) =
          sumNat Gn (fun u => wX xz.1 * wZ xz.2 * wY (G.add (G.neg u) xz.1)) := by
        refine sumNat_congr Gn _ _ (fun u hu => ?_)
        have hult := List.mem_range.mp hu
        rw [sumNat_map]
        have hiff : ∀ v ∈ Gn,
            (if G.add u v = c then wX xz.1 * wY (G.add (G.neg u) xz.1) * wZ xz.2 else 0) =
            (if v = G.add (G.neg u) c then wX xz.1 * wZ xz.2 * wY (G.add (G.neg u) xz.1) else 0) := by
          intro v hv
          have hvlt := List.mem_range.mp hv
          have heqv : G.add u v = c ↔ v = G.add (G.neg u) c := by
            constructor
            · intro h; subst h
              rw [← G.add_assoc (G.neg u) (G.neg_lt u hult) u hult v hvlt, G.neg_add u hult, G.zero_add v hvlt]
            · intro h; subst h
              rw [← G.add_assoc u hult (G.neg u) (G.neg_lt u hult) c hclt, G.add_neg u hult, G.zero_add c hclt]
          by_cases h : v = G.add (G.neg u) c
          · have h1 := heqv.mpr h; simp only [h1, ↓reduceIte]; simp only [h, ↓reduceIte]; grind
          · simp only [h, show G.add u v ≠ c from fun h' => h (heqv.mp h'), ↓reduceIte]
        rw [sumNat_congr Gn _ _ hiff]
        exact sumNat_ite_unique Gn List.nodup_range (G.add (G.neg u) c)
          (List.mem_range.mpr (G.add_lt _ (G.neg_lt u hult) c hclt)) _
      rw [hinner, sumNat_mul_left, G.sumNat_group_bijection wY xz.1 hxlt]
    · simp only [hsub, false_and, ↓reduceIte]
      have h0 : ∀ u ∈ Gn, sumNat (Gn.map (fun v => (u, v))) (fun _ => 0) = 0 := fun u _ => by
        rw [sumNat_const, Nat.mul_zero]
      rw [sumNat_congr Gn _ _ h0, sumNat_const, Nat.mul_zero]
  -- (2b) Marginal `wBC (u, v) c`: equals `jointDiffDist wX wY wZ u v` when `u + v = c`, else `0`!
  have hwBC : ∀ uv ∈ G2, ∀ c ∈ Gn,
      sumNat G2 (fun xz => w3 xz uv c) =
      if G.add uv.1 uv.2 = c then G.jointDiffDist wX wY wZ uv.1 uv.2 else 0 := by
    intro uv huv c hc
    have ⟨hult, hvlt⟩ : uv.1 < n ∧ uv.2 < n := by
      simp only [G2, Gn, List.mem_flatMap, List.mem_map, List.mem_range] at huv
      obtain ⟨a, ha, b, hb, heq⟩ := huv; cases heq; exact ⟨ha, hb⟩
    have hclt : c < n := List.mem_range.mp hc
    dsimp only [G2, w3]
    rw [sumNat_flatMap]
    by_cases hadd : G.add uv.1 uv.2 = c
    · simp only [hadd, and_true, ↓reduceIte]
      unfold jointDiffDist
      refine sumNat_congr Gn _ _ (fun x hx => ?_)
      have hxlt := List.mem_range.mp hx
      rw [sumNat_map]
      -- LHS is `∑_z (if x - z = c then wX x * wY ((-u)+x) * wZ z else 0)`
      -- RHS is `∑_y ∑_z (if x - y = u ∧ y - z = v then wX x * wY y * wZ z else 0)`!
      -- Note: `x - y = u` uniquely fixes `y = (-u) + x`, and then `y - z = v ↔ x - z = u + v = c`!
      rw [sumNat_swap]
      refine sumNat_congr Gn _ _ (fun z hz => ?_)
      have hzlt := List.mem_range.mp hz
      have hiff : ∀ y ∈ Gn,
          (if G.sub x y = uv.1 ∧ G.sub y z = uv.2 then wX x * wY y * wZ z else 0) =
          (if y = G.add (G.neg uv.1) x then
            (if G.sub x z = c then wX x * wY y * wZ z else 0) else 0) := by
        intro y hy
        have hylt := List.mem_range.mp hy
        have heqy : G.sub x y = uv.1 ↔ y = G.add (G.neg uv.1) x := by
          constructor
          · intro h; rw [← h]; exact (G.recover_y hxlt hylt).symm
          · intro h; rw [h]; exact G.sub_recover_y hxlt hult
        by_cases hy1 : y = G.add (G.neg uv.1) x
        · have hsub1 : G.sub x y = uv.1 := heqy.mpr hy1
          have heqz : G.sub y z = uv.2 ↔ G.sub x z = c := by
            rw [← hadd, ← G.sub_add_sub hxlt hylt hzlt, hsub1]
            constructor
            · intro h; rw [h]
            · intro h
              calc G.sub y z = G.add G.zero (G.sub y z) := (G.zero_add _ (G.sub_lt hylt hzlt)).symm
                _ = G.add (G.add (G.neg uv.1) uv.1) (G.sub y z) := by rw [G.neg_add uv.1 hult]
                _ = G.add (G.neg uv.1) (G.add uv.1 (G.sub y z)) := G.add_assoc _ (G.neg_lt _ hult) _ hult _ (G.sub_lt hylt hzlt)
                _ = G.add (G.neg uv.1) (G.add uv.1 uv.2) := by rw [h]
                _ = G.add (G.add (G.neg uv.1) uv.1) uv.2 := (G.add_assoc _ (G.neg_lt _ hult) _ hult _ hvlt).symm
                _ = G.add G.zero uv.2 := by rw [G.neg_add uv.1 hult]
                _ = uv.2 := G.zero_add uv.2 hvlt
          by_cases hcz : G.sub x z = c
          · have hsub2 : G.sub y z = uv.2 := heqz.mpr hcz
            simp only [hsub1, hsub2, hcz, and_self, ↓reduceIte]
            simp only [hy1, ↓reduceIte]
          · have hnsub2 : G.sub y z ≠ uv.2 := fun h => hcz (heqz.mp h)
            simp only [hsub1, hnsub2, hcz, and_false, ↓reduceIte]
            simp only [hy1, ↓reduceIte]
        · simp only [hy1, show G.sub x y ≠ uv.1 from fun h => hy1 (heqy.mp h), false_and, ↓reduceIte]
      rw [sumNat_congr Gn _ _ hiff]
      exact (sumNat_ite_unique Gn List.nodup_range (G.add (G.neg uv.1) x)
        (List.mem_range.mpr (G.add_lt _ (G.neg_lt _ hult) x hxlt))
        (fun y => if G.sub x z = c then wX x * wY y * wZ z else 0)).symm
    · simp only [hadd, and_false, ↓reduceIte]
      have h0 : ∀ x ∈ Gn, sumNat (Gn.map (fun z => (x, z))) (fun _ => 0) = 0 := fun x _ => by
        rw [sumNat_const, Nat.mul_zero]
      rw [sumNat_congr Gn _ _ h0, sumNat_const, Nat.mul_zero]
  -- (2c) Marginal `wC c`: equals `WY * G.diffDist wX wZ c`!
  have hwC : ∀ c ∈ Gn, sumNat G2 (fun xz => sumNat G2 (fun uv => w3 xz uv c)) = WY * G.diffDist wX wZ c := by
    intro c hc
    rw [sumNat_congr G2 _ _ (fun xz hxz => hwAC xz hxz c hc)]
    dsimp only [G2, diffDist]
    rw [sumNat_flatMap, ← sumNat_mul_left]
    refine sumNat_congr Gn _ _ (fun x _ => ?_)
    rw [sumNat_map, ← sumNat_mul_left]
    refine sumNat_congr Gn _ _ (fun z _ => ?_)
    by_cases h : G.sub x z = c <;> simp [h] <;> grind
  -- (2d) Evaluate `P_AC = ∏_c ∏_{x,z} wAC^{wAC}` = `WY^W * N(X)^{WY*WZ} * N(Z)^{WX*WY}`!
  have hP_AC : prodNat Gn (fun c => prodNat G2 (fun xz => (sumNat G2 (fun uv => w3 xz uv c)) ^ (sumNat G2 (fun uv => w3 xz uv c)))) =
               WY ^ W * (negentPow Gn wX) ^ (WY * WZ) * (negentPow Gn wZ) ^ (WX * WY) := by
    have h1 : prodNat Gn (fun c => prodNat G2 (fun xz => (sumNat G2 (fun uv => w3 xz uv c)) ^ (sumNat G2 (fun uv => w3 xz uv c)))) =
              prodNat G2 (fun xz => (wX xz.1 * wZ xz.2 * WY) ^ (wX xz.1 * wZ xz.2 * WY)) := by
      rw [prodNat_swap]
      refine prodNat_congr G2 _ _ (fun xz hxz => ?_)
      have ⟨hxlt, hzlt⟩ : xz.1 < n ∧ xz.2 < n := by
        simp only [G2, Gn, List.mem_flatMap, List.mem_map, List.mem_range] at hxz
        obtain ⟨a, ha, b, hb, heq⟩ := hxz; cases heq; exact ⟨ha, hb⟩
      have hcongr : prodNat Gn (fun c => (sumNat G2 (fun uv => w3 xz uv c)) ^ (sumNat G2 (fun uv => w3 xz uv c))) =
                    prodNat Gn (fun c => if c = G.sub xz.1 xz.2 then (wX xz.1 * wZ xz.2 * WY) ^ (wX xz.1 * wZ xz.2 * WY) else 1) := by
        refine prodNat_congr Gn _ _ (fun c hc => ?_)
        rw [hwAC xz hxz c hc]
        by_cases h : G.sub xz.1 xz.2 = c
        · simp [h]
        · simp [h, show c ≠ G.sub xz.1 xz.2 from fun h' => h h'.symm]
      rw [hcongr]
      exact prodNat_ite_unique Gn List.nodup_range (G.sub xz.1 xz.2)
        (List.mem_range.mpr (G.sub_lt hxlt hzlt)) _
    rw [h1]
    dsimp only [G2]
    rw [prodNat_flatMap]
    have h2 : prodNat Gn (fun x => prodNat (Gn.map (fun z => (x, z))) (fun xz => (wX xz.1 * wZ xz.2 * WY) ^ (wX xz.1 * wZ xz.2 * WY))) =
              prodNat Gn (fun x => prodNat Gn (fun z =>
                WY ^ (wX x * WY * wZ z) * ((wX x ^ wX x) ^ (WY * wZ z) * (wZ z ^ wZ z) ^ (wX x * WY)))) := by
      refine prodNat_congr Gn _ _ (fun x _ => ?_)
      rw [prodNat_map]
      refine prodNat_congr Gn _ _ (fun z _ => ?_)
      rw [Nat.mul_pow, Nat.mul_pow]
      have hpa : wX x ^ (wX x * wZ z * WY) = (wX x ^ wX x) ^ (WY * wZ z) := by
        rw [← Nat.pow_mul]; congr 1; grind
      have hpb : wZ z ^ (wX x * wZ z * WY) = (wZ z ^ wZ z) ^ (wX x * WY) := by
        rw [← Nat.pow_mul]; congr 1; grind
      have hpc : WY ^ (wX x * wZ z * WY) = WY ^ (wX x * WY * wZ z) := by congr 1; grind
      rw [hpa, hpb, hpc]; grind
    rw [h2]
    have hsplit : prodNat Gn (fun x => prodNat Gn (fun z =>
        WY ^ (wX x * WY * wZ z) * ((wX x ^ wX x) ^ (WY * wZ z) * (wZ z ^ wZ z) ^ (wX x * WY)))) =
        prodNat Gn (fun x => WY ^ (wX x * WY * WZ)) *
        (prodNat Gn (fun x => (wX x ^ wX x) ^ (WY * WZ)) *
         prodNat Gn (fun x => (negentPow Gn wZ) ^ (wX x * WY))) := by
      have hin : ∀ x ∈ Gn,
          prodNat Gn (fun z => WY ^ (wX x * WY * wZ z) * ((wX x ^ wX x) ^ (WY * wZ z) * (wZ z ^ wZ z) ^ (wX x * WY))) =
          WY ^ (wX x * WY * WZ) * ((wX x ^ wX x) ^ (WY * WZ) * (negentPow Gn wZ) ^ (wX x * WY)) := by
        intro x _
        rw [prodNat_mul, prodNat_mul, prodNat_const_pow, prodNat_const_pow, prodNat_pow]
        rw [sumNat_mul_left, sumNat_mul_left]; rfl
      rw [prodNat_congr Gn _ _ hin, prodNat_mul, prodNat_mul]
    rw [hsplit, prodNat_const_pow, prodNat_pow, prodNat_const_pow]
    have hs1 : sumNat Gn (fun x => wX x * WY * WZ) = W := by
      have : sumNat Gn (fun x => wX x * WY * WZ) = sumNat Gn (fun x => wX x * (WY * WZ)) :=
        sumNat_congr Gn _ _ (fun x _ => by grind)
      rw [this, sumNat_mul_right]; dsimp only [W, WX]; grind
    have hs2 : sumNat Gn (fun x => wX x * WY) = WX * WY := sumNat_mul_right Gn WY wX
    rw [hs1, hs2]; dsimp only [negentPow]; grind
  -- (2e) Evaluate `P_BC = ∏_c ∏_{u,v} wBC^{wBC}` = `∏_{u,v} jointDiffDist(u,v)^{jointDiffDist(u,v)}`!
  have hP_BC : prodNat Gn (fun c => prodNat G2 (fun uv => (sumNat G2 (fun xz => w3 xz uv c)) ^ (sumNat G2 (fun xz => w3 xz uv c)))) =
               prodNat Gn (fun u => prodNat Gn (fun v => (G.jointDiffDist wX wY wZ u v) ^ (G.jointDiffDist wX wY wZ u v))) := by
    rw [prodNat_swap]
    have h1 : prodNat G2 (fun uv => prodNat Gn (fun c => (sumNat G2 (fun xz => w3 xz uv c)) ^ (sumNat G2 (fun xz => w3 xz uv c)))) =
              prodNat G2 (fun uv => (G.jointDiffDist wX wY wZ uv.1 uv.2) ^ (G.jointDiffDist wX wY wZ uv.1 uv.2)) := by
      refine prodNat_congr G2 _ _ (fun uv huv => ?_)
      have ⟨hult, hvlt⟩ : uv.1 < n ∧ uv.2 < n := by
        simp only [G2, Gn, List.mem_flatMap, List.mem_map, List.mem_range] at huv
        obtain ⟨a, ha, b, hb, heq⟩ := huv; cases heq; exact ⟨ha, hb⟩
      have hcongr : prodNat Gn (fun c => (sumNat G2 (fun xz => w3 xz uv c)) ^ (sumNat G2 (fun xz => w3 xz uv c))) =
                    prodNat Gn (fun c => if c = G.add uv.1 uv.2 then (G.jointDiffDist wX wY wZ uv.1 uv.2) ^ (G.jointDiffDist wX wY wZ uv.1 uv.2) else 1) := by
        refine prodNat_congr Gn _ _ (fun c hc => ?_)
        rw [hwBC uv huv c hc]
        by_cases h : G.add uv.1 uv.2 = c
        · simp [h]
        · simp [h, show c ≠ G.add uv.1 uv.2 from fun h' => h h'.symm]
      rw [hcongr]
      exact prodNat_ite_unique Gn List.nodup_range (G.add uv.1 uv.2)
        (List.mem_range.mpr (G.add_lt _ hult _ hvlt)) _
    rw [h1]
    dsimp only [G2]
    rw [prodNat_flatMap]
    exact prodNat_congr Gn _ _ (fun u _ => prodNat_map Gn _ _)
  -- (2f) Evaluate `N(C) = WY^W * N(X - Z)^{WY}`!
  have hP_C : negentPow Gn (fun c => sumNat G2 (fun xz => sumNat G2 (fun uv => w3 xz uv c))) =
              WY ^ W * (negentPow Gn (G.diffDist wX wZ)) ^ WY := by
    unfold negentPow
    have hcongr : prodNat Gn (fun c => (sumNat G2 (fun xz => sumNat G2 (fun uv => w3 xz uv c))) ^
                                       (sumNat G2 (fun xz => sumNat G2 (fun uv => w3 xz uv c)))) =
                  prodNat Gn (fun c => (WY * G.diffDist wX wZ c) ^ (WY * G.diffDist wX wZ c)) :=
      prodNat_congr Gn _ _ (fun c hc => by rw [hwC c hc])
    rw [hcongr]
    have hsc := negentPow_scale Gn WY (G.diffDist wX wZ)
    unfold negentPow at hsc; dsimp only at hsc
    rw [hsc, G.diffDist_sum wX wZ]
    have hWeq : WY * (WX * WZ) = W := by dsimp only [W, WX, WY, WZ]; grind
    rw [hWeq]
  -- (2g) Evaluate `P_ABC = N(X)^{WY*WZ} * N(Y)^{WX*WZ} * N(Z)^{WX*WY}`!
  have hP_ABC : prodNat Gn (fun c => prodNat G2 (fun xz => prodNat G2 (fun uv => w3 xz uv c ^ w3 xz uv c))) =
                (negentPow Gn wX) ^ (WY * WZ) * (negentPow Gn wY) ^ (WX * WZ) * (negentPow Gn wZ) ^ (WX * WY) := by
    rw [prodNat_swap]
    have h1 : prodNat G2 (fun xz => prodNat Gn (fun c => prodNat G2 (fun uv => w3 xz uv c ^ w3 xz uv c))) =
              prodNat G2 (fun xz => prodNat Gn (fun y => (wX xz.1 * wY y * wZ xz.2) ^ (wX xz.1 * wY y * wZ xz.2))) := by
      refine prodNat_congr G2 _ _ (fun xz hxz => ?_)
      have ⟨hxlt, hzlt⟩ : xz.1 < n ∧ xz.2 < n := by
        simp only [G2, Gn, List.mem_flatMap, List.mem_map, List.mem_range] at hxz
        obtain ⟨a, ha, b, hb, heq⟩ := hxz; cases heq; exact ⟨ha, hb⟩
      -- Collapse `c` to `c0 = x - z`, then collapse `v` to `(-u) + c0`, then re-index `u ↦ y = (-u) + x`!
      have hc_coll : prodNat Gn (fun c => prodNat G2 (fun uv => w3 xz uv c ^ w3 xz uv c)) =
                     prodNat G2 (fun uv => (if G.add uv.1 uv.2 = G.sub xz.1 xz.2 then
                       wX xz.1 * wY (G.add (G.neg uv.1) xz.1) * wZ xz.2 else 0) ^
                       (if G.add uv.1 uv.2 = G.sub xz.1 xz.2 then
                       wX xz.1 * wY (G.add (G.neg uv.1) xz.1) * wZ xz.2 else 0)) := by
        have hcongr : prodNat Gn (fun c => prodNat G2 (fun uv => w3 xz uv c ^ w3 xz uv c)) =
                      prodNat Gn (fun c => if c = G.sub xz.1 xz.2 then
                        prodNat G2 (fun uv => (if G.add uv.1 uv.2 = G.sub xz.1 xz.2 then
                          wX xz.1 * wY (G.add (G.neg uv.1) xz.1) * wZ xz.2 else 0) ^
                          (if G.add uv.1 uv.2 = G.sub xz.1 xz.2 then
                          wX xz.1 * wY (G.add (G.neg uv.1) xz.1) * wZ xz.2 else 0)) else 1) := by
          refine prodNat_congr Gn _ _ (fun c _ => ?_)
          by_cases h : c = G.sub xz.1 xz.2
          · subst h; simp only [↓reduceIte]
            refine prodNat_congr G2 _ _ (fun uv _ => ?_)
            dsimp only [w3]; simp
          · simp only [h, ↓reduceIte]
            have h1s : prodNat G2 (fun uv => w3 xz uv c ^ w3 xz uv c) = prodNat G2 (fun _ => 1) := by
              refine prodNat_congr G2 _ _ (fun uv _ => ?_)
              dsimp only [w3]; simp [show G.sub xz.1 xz.2 ≠ c from fun h' => h h'.symm]
            rw [h1s, prodNat_const_one]
        rw [hcongr]
        exact prodNat_ite_unique Gn List.nodup_range (G.sub xz.1 xz.2)
          (List.mem_range.mpr (G.sub_lt hxlt hzlt)) _
      rw [hc_coll]
      dsimp only [G2]
      rw [prodNat_flatMap]
      have hu_coll : prodNat Gn (fun u => prodNat (Gn.map (fun v => (u, v))) (fun uv =>
          (if G.add uv.1 uv.2 = G.sub xz.1 xz.2 then wX xz.1 * wY (G.add (G.neg uv.1) xz.1) * wZ xz.2 else 0) ^
          (if G.add uv.1 uv.2 = G.sub xz.1 xz.2 then wX xz.1 * wY (G.add (G.neg uv.1) xz.1) * wZ xz.2 else 0))) =
          prodNat Gn (fun u => (wX xz.1 * wY (G.add (G.neg u) xz.1) * wZ xz.2) ^ (wX xz.1 * wY (G.add (G.neg u) xz.1) * wZ xz.2)) := by
        refine prodNat_congr Gn _ _ (fun u hu => ?_)
        have hult := List.mem_range.mp hu
        rw [prodNat_map]
        have hclt := G.sub_lt hxlt hzlt
        have hcongr : prodNat Gn (fun v =>
            (if G.add u v = G.sub xz.1 xz.2 then wX xz.1 * wY (G.add (G.neg u) xz.1) * wZ xz.2 else 0) ^
            (if G.add u v = G.sub xz.1 xz.2 then wX xz.1 * wY (G.add (G.neg u) xz.1) * wZ xz.2 else 0)) =
            prodNat Gn (fun v => if v = G.add (G.neg u) (G.sub xz.1 xz.2) then
              (wX xz.1 * wY (G.add (G.neg u) xz.1) * wZ xz.2) ^ (wX xz.1 * wY (G.add (G.neg u) xz.1) * wZ xz.2) else 1) := by
          refine prodNat_congr Gn _ _ (fun v hv => ?_)
          have hvlt := List.mem_range.mp hv
          have heqv : G.add u v = G.sub xz.1 xz.2 ↔ v = G.add (G.neg u) (G.sub xz.1 xz.2) := by
            constructor
            · intro h; rw [← h, ← G.add_assoc (G.neg u) (G.neg_lt u hult) u hult v hvlt, G.neg_add u hult, G.zero_add v hvlt]
            · intro h; rw [h, ← G.add_assoc u hult (G.neg u) (G.neg_lt u hult) _ hclt, G.add_neg u hult, G.zero_add _ hclt]
          by_cases h : v = G.add (G.neg u) (G.sub xz.1 xz.2)
          · have h1 := heqv.mpr h; simp only [h1, ↓reduceIte]; simp only [h, ↓reduceIte]
          · simp only [h, show G.add u v ≠ G.sub xz.1 xz.2 from fun h' => h (heqv.mp h'), ↓reduceIte]
        rw [hcongr]
        exact prodNat_ite_unique Gn List.nodup_range (G.add (G.neg u) (G.sub xz.1 xz.2))
          (List.mem_range.mpr (G.add_lt _ (G.neg_lt u hult) _ hclt)) _
      rw [hu_coll]
      -- Bijection `u ↦ (-u) + xz.1` for `prodNat` (identical to `sumNat_group_bijection`)!
      let g : Nat → Nat := fun y => (wX xz.1 * wY y * wZ xz.2) ^ (wX xz.1 * wY y * wZ xz.2)
      have hpbij : prodNat Gn (fun u => g (G.add (G.neg u) xz.1)) = prodNat Gn g := by
        have hstep : prodNat Gn (fun u => g (G.add (G.neg u) xz.1)) =
                     prodNat Gn (fun u => prodNat Gn (fun y => if y = G.add (G.neg u) xz.1 then g y else 1)) := by
          refine prodNat_congr Gn _ _ (fun u hu => ?_)
          exact (prodNat_ite_unique Gn List.nodup_range (G.add (G.neg u) xz.1)
            (List.mem_range.mpr (G.add_lt _ (G.neg_lt u (List.mem_range.mp hu)) _ hxlt)) g).symm
        rw [hstep, prodNat_swap]
        refine prodNat_congr Gn _ _ (fun y hy => ?_)
        have hylt := List.mem_range.mp hy
        have hiff : ∀ u ∈ Gn,
            (if y = G.add (G.neg u) xz.1 then g y else 1) = (if u = G.sub xz.1 y then g y else 1) := by
          intro u hu
          have hult := List.mem_range.mp hu
          have heq : y = G.add (G.neg u) xz.1 ↔ u = G.sub xz.1 y := by
            constructor
            · intro h; subst h; exact (G.sub_recover_y hxlt hult).symm
            · intro h; subst h; exact (G.recover_y hxlt hylt).symm
          exact ite_iff_eq heq (g y) 1
        rw [prodNat_congr Gn _ _ hiff]
        exact prodNat_ite_unique Gn List.nodup_range (G.sub xz.1 y)
          (List.mem_range.mpr (G.sub_lt hxlt hylt)) (fun _ => g y)
      exact hpbij
    rw [h1]
    dsimp only [G2]
    rw [prodNat_flatMap]
    have h2 : prodNat Gn (fun x => prodNat (Gn.map (fun z => (x, z))) (fun xz =>
        prodNat Gn (fun y => (wX xz.1 * wY y * wZ xz.2) ^ (wX xz.1 * wY y * wZ xz.2)))) =
        prodNat Gn (fun x => prodNat Gn (fun z => prodNat Gn (fun y =>
          (wX x ^ wX x) ^ (wY y * wZ z) * ((wY y ^ wY y) ^ (wX x * wZ z) * (wZ z ^ wZ z) ^ (wX x * wY y))))) := by
      refine prodNat_congr Gn _ _ (fun x _ => ?_)
      rw [prodNat_map]
      refine prodNat_congr Gn _ _ (fun z _ => prodNat_congr Gn _ _ (fun y _ => ?_))
      rw [Nat.mul_pow, Nat.mul_pow]
      have hpa : wX x ^ (wX x * wY y * wZ z) = (wX x ^ wX x) ^ (wY y * wZ z) := by rw [← Nat.pow_mul]; congr 1; grind
      have hpb : wY y ^ (wX x * wY y * wZ z) = (wY y ^ wY y) ^ (wX x * wZ z) := by rw [← Nat.pow_mul]; congr 1; grind
      have hpc : wZ z ^ (wX x * wY y * wZ z) = (wZ z ^ wZ z) ^ (wX x * wY y) := by rw [← Nat.pow_mul]; congr 1; grind
      rw [hpa, hpb, hpc]; grind
    rw [h2]
    have h3 : ∀ x ∈ Gn, ∀ z ∈ Gn,
        prodNat Gn (fun y => (wX x ^ wX x) ^ (wY y * wZ z) * ((wY y ^ wY y) ^ (wX x * wZ z) * (wZ z ^ wZ z) ^ (wX x * wY y))) =
        (wX x ^ wX x) ^ (WY * wZ z) * ((negentPow Gn wY) ^ (wX x * wZ z) * (wZ z ^ wZ z) ^ (wX x * WY)) := by
      intro x _ z _
      rw [prodNat_mul, prodNat_mul, prodNat_const_pow, prodNat_pow, prodNat_const_pow,
          sumNat_mul_right, sumNat_mul_left]; rfl
    have h4 : prodNat Gn (fun x => prodNat Gn (fun z =>
        (wX x ^ wX x) ^ (WY * wZ z) * ((negentPow Gn wY) ^ (wX x * wZ z) * (wZ z ^ wZ z) ^ (wX x * WY)))) =
        (negentPow Gn wX) ^ (WY * WZ) * ((negentPow Gn wY) ^ (WX * WZ) * (negentPow Gn wZ) ^ (WX * WY)) := by
      have hin : ∀ x ∈ Gn,
          prodNat Gn (fun z => (wX x ^ wX x) ^ (WY * wZ z) * ((negentPow Gn wY) ^ (wX x * wZ z) * (wZ z ^ wZ z) ^ (wX x * WY))) =
          (wX x ^ wX x) ^ (WY * WZ) * ((negentPow Gn wY) ^ (wX x * WZ) * (negentPow Gn wZ) ^ (wX x * WY)) := by
        intro x _
        rw [prodNat_mul, prodNat_mul, prodNat_const_pow, prodNat_const_pow, prodNat_pow,
            sumNat_mul_left, sumNat_mul_left]; rfl
      rw [prodNat_congr Gn _ _ hin, prodNat_mul, prodNat_mul, prodNat_pow, prodNat_const_pow, prodNat_const_pow,
          sumNat_mul_right, sumNat_mul_right]; rfl
    rw [prodNat_congr Gn _ _ (fun x hx => prodNat_congr Gn _ _ (fun z hz => h3 x hx z hz)), h4]
    grind
  -- Step 3: Cancel `WY^W * N(X)^{WY*WZ} * N(Z)^{WX*WY}` from `hssa` to get
  -- `N(X - Y, Y - Z) ≤ N(X - Z)^{WY} * N(Y)^{WX * WZ}`!
  rw [hP_AC, hP_BC, hP_C, hP_ABC] at hssa
  have hjoint_ub : prodNat Gn (fun u => prodNat Gn (fun v => (G.jointDiffDist wX wY wZ u v) ^ (G.jointDiffDist wX wY wZ u v))) ≤
                   (negentPow Gn (G.diffDist wX wZ)) ^ WY * (negentPow Gn wY) ^ (WX * WZ) := by
    by_cases hWY0 : WY = 0
    · -- If `WY = 0`, every `wY y = 0`, so every `jointDiffDist = 0`, LHS = 1 ≤ RHS!
      have hwy_zero : ∀ y ∈ Gn, wY y = 0 := fun y hy => by
        have hle : wY y ≤ WY := sumNat_pos_mem (f := wY) hy
        omega
      have hjd0 : ∀ u ∈ Gn, ∀ v ∈ Gn, G.jointDiffDist wX wY wZ u v = 0 := by
        intro u _ v _
        unfold jointDiffDist
        have h1 : ∀ x ∈ Gn, sumNat Gn (fun y => sumNat Gn (fun z =>
            if G.sub x y = u ∧ G.sub y z = v then wX x * wY y * wZ z else 0)) = 0 := fun x _ => by
          have h2 : ∀ y ∈ Gn, sumNat Gn (fun z =>
              if G.sub x y = u ∧ G.sub y z = v then wX x * wY y * wZ z else 0) = 0 := fun y hy => by
            rw [hwy_zero y hy]
            have h3 : sumNat Gn (fun z => if G.sub x y = u ∧ G.sub y z = v then wX x * 0 * wZ z else 0) =
                      sumNat Gn (fun _ => 0) := sumNat_congr Gn _ _ (fun z _ => by split <;> simp)
            rw [h3, sumNat_const, Nat.mul_zero]
          rw [sumNat_congr Gn _ _ h2, sumNat_const, Nat.mul_zero]
        rw [sumNat_congr Gn _ _ h1, sumNat_const, Nat.mul_zero]
      have hlhs1 : prodNat Gn (fun u => prodNat Gn (fun v => (G.jointDiffDist wX wY wZ u v) ^ (G.jointDiffDist wX wY wZ u v))) = 1 := by
        have h1 : prodNat Gn (fun u => prodNat Gn (fun v => (G.jointDiffDist wX wY wZ u v) ^ (G.jointDiffDist wX wY wZ u v))) =
                  prodNat Gn (fun _ => 1) := by
          refine prodNat_congr Gn _ _ (fun u hu => ?_)
          have h2 : prodNat Gn (fun v => (G.jointDiffDist wX wY wZ u v) ^ (G.jointDiffDist wX wY wZ u v)) =
                    prodNat Gn (fun _ => 1) :=
            prodNat_congr Gn _ _ (fun v hv => by rw [hjd0 u hu v hv])
          rw [h2, prodNat_const_one]
        rw [h1, prodNat_const_one]
      rw [hlhs1]
      exact Nat.mul_pos (Nat.pow_pos (negentPow_pos _ _)) (Nat.pow_pos (negentPow_pos _ _))
    · let K := WY ^ W * (negentPow Gn wX) ^ (WY * WZ) * (negentPow Gn wZ) ^ (WX * WY)
      have hK_pos : 0 < K := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega))
        (Nat.pow_pos (negentPow_pos _ _))) (Nat.pow_pos (negentPow_pos _ _))
      have hrew_r : WY ^ W * (negentPow Gn (G.diffDist wX wZ)) ^ WY *
                    ((negentPow Gn wX) ^ (WY * WZ) * (negentPow Gn wY) ^ (WX * WZ) * (negentPow Gn wZ) ^ (WX * WY)) =
                    K * ((negentPow Gn (G.diffDist wX wZ)) ^ WY * (negentPow Gn wY) ^ (WX * WZ)) := by
        dsimp only [K]; grind
      rw [hrew_r] at hssa
      exact Nat.le_of_mul_le_mul_left hssa hK_pos
  -- Step 4: Apply `zero_log_shannon_subadditivity` to `jointDiffDist wX wY wZ`!
  have hsub := zero_log_shannon_subadditivity Gn Gn (G.jointDiffDist wX wY wZ)
  dsimp only at hsub
  have hmU : ∀ u ∈ Gn, sumNat Gn (fun v => G.jointDiffDist wX wY wZ u v) = WZ * G.diffDist wX wY u := by
    intro u _
    unfold jointDiffDist diffDist
    rw [sumNat_swap, ← sumNat_mul_left]
    refine sumNat_congr Gn _ _ (fun x _ => ?_)
    rw [sumNat_swap, ← sumNat_mul_left]
    refine sumNat_congr Gn _ _ (fun y hy => ?_)
    have hylt := List.mem_range.mp hy
    rw [sumNat_swap]
    by_cases hxy : G.sub x y = u
    · simp only [hxy, true_and, ↓reduceIte]
      have hinner : sumNat Gn (fun z => sumNat Gn (fun v => if G.sub y z = v then wX x * wY y * wZ z else 0)) =
                    sumNat Gn (fun z => wX x * wY y * wZ z) := by
        refine sumNat_congr Gn _ _ (fun z hz => ?_)
        have hcomm : sumNat Gn (fun v => if G.sub y z = v then wX x * wY y * wZ z else 0) =
                     sumNat Gn (fun v => if v = G.sub y z then wX x * wY y * wZ z else 0) :=
          sumNat_congr Gn _ _ (fun v _ => ite_eq_comm _ _ _ _)
        rw [hcomm]
        exact sumNat_ite_unique Gn List.nodup_range (G.sub y z)
          (List.mem_range.mpr (G.sub_lt hylt (List.mem_range.mp hz))) _
      rw [hinner, sumNat_mul_left]; dsimp only [WZ]; grind
    · simp only [hxy, false_and, ↓reduceIte, Nat.mul_zero]
      have h0 : ∀ z ∈ Gn, sumNat Gn (fun _ => 0) = 0 := fun z _ => by rw [sumNat_const, Nat.mul_zero]
      rw [sumNat_congr Gn _ _ h0, sumNat_const, Nat.mul_zero]
  have hmV : ∀ v ∈ Gn, sumNat Gn (fun u => G.jointDiffDist wX wY wZ u v) = WX * G.diffDist wY wZ v := by
    intro v _
    unfold jointDiffDist diffDist
    rw [sumNat_swap, ← sumNat_mul_left]
    have hswap1 : sumNat Gn (fun x => sumNat Gn (fun u => sumNat Gn (fun y => sumNat Gn (fun z =>
        if G.sub x y = u ∧ G.sub y z = v then wX x * wY y * wZ z else 0)))) =
        sumNat Gn (fun y => sumNat Gn (fun z => sumNat Gn (fun x => sumNat Gn (fun u =>
          if G.sub x y = u ∧ G.sub y z = v then wX x * wY y * wZ z else 0)))) := by
      have hstep : ∀ x ∈ Gn, sumNat Gn (fun u => sumNat Gn (fun y => sumNat Gn (fun z =>
          if G.sub x y = u ∧ G.sub y z = v then wX x * wY y * wZ z else 0))) =
          sumNat Gn (fun y => sumNat Gn (fun z => sumNat Gn (fun u =>
            if G.sub x y = u ∧ G.sub y z = v then wX x * wY y * wZ z else 0))) := fun x _ => by
        rw [sumNat_swap]
        exact sumNat_congr Gn _ _ (fun y _ => sumNat_swap Gn Gn _)
      rw [sumNat_congr Gn _ _ hstep, sumNat_swap]
      exact sumNat_congr Gn _ _ (fun y _ => sumNat_swap Gn Gn _)
    rw [hswap1]
    refine sumNat_congr Gn _ _ (fun y hy => ?_)
    have hylt := List.mem_range.mp hy
    rw [← sumNat_mul_left]
    refine sumNat_congr Gn _ _ (fun z _ => ?_)
    by_cases hyz : G.sub y z = v
    · simp only [hyz, and_true, ↓reduceIte]
      have hinner : sumNat Gn (fun x => sumNat Gn (fun u => if G.sub x y = u then wX x * wY y * wZ z else 0)) =
                    sumNat Gn (fun x => wX x * (wY y * wZ z)) := by
        refine sumNat_congr Gn _ _ (fun x hx => ?_)
        have hcomm : sumNat Gn (fun u => if G.sub x y = u then wX x * wY y * wZ z else 0) =
                     sumNat Gn (fun u => if u = G.sub x y then wX x * wY y * wZ z else 0) :=
          sumNat_congr Gn _ _ (fun u _ => ite_eq_comm _ _ _ _)
        rw [hcomm, sumNat_ite_unique Gn List.nodup_range (G.sub x y)
          (List.mem_range.mpr (G.sub_lt (List.mem_range.mp hx) hylt)) _]; grind
      rw [hinner, sumNat_mul_right]
    · simp only [hyz, and_false, ↓reduceIte, Nat.mul_zero]
      have h0 : ∀ x ∈ Gn, sumNat Gn (fun _ => 0) = 0 := fun x _ => by rw [sumNat_const, Nat.mul_zero]
      rw [sumNat_congr Gn _ _ h0, sumNat_const, Nat.mul_zero]
  have hNU : negentPow Gn (fun u => sumNat Gn (fun v => G.jointDiffDist wX wY wZ u v)) =
             WZ ^ W * (negentPow Gn (G.diffDist wX wY)) ^ WZ := by
    unfold negentPow
    have hcongr : prodNat Gn (fun u => (sumNat Gn (fun v => G.jointDiffDist wX wY wZ u v)) ^
                                       (sumNat Gn (fun v => G.jointDiffDist wX wY wZ u v))) =
                  prodNat Gn (fun u => (WZ * G.diffDist wX wY u) ^ (WZ * G.diffDist wX wY u)) :=
      prodNat_congr Gn _ _ (fun u hu => by rw [hmU u hu])
    rw [hcongr]
    have hsc := negentPow_scale Gn WZ (G.diffDist wX wY)
    unfold negentPow at hsc; dsimp only at hsc
    rw [hsc, G.diffDist_sum wX wY]
    have : WZ * (WX * WY) = W := by dsimp only [W, WX, WY, WZ]; grind
    rw [this]
  have hNV : negentPow Gn (fun v => sumNat Gn (fun u => G.jointDiffDist wX wY wZ u v)) =
             WX ^ W * (negentPow Gn (G.diffDist wY wZ)) ^ WX := by
    unfold negentPow
    have hcongr : prodNat Gn (fun v => (sumNat Gn (fun u => G.jointDiffDist wX wY wZ u v)) ^
                                       (sumNat Gn (fun u => G.jointDiffDist wX wY wZ u v))) =
                  prodNat Gn (fun v => (WX * G.diffDist wY wZ v) ^ (WX * G.diffDist wY wZ v)) :=
      prodNat_congr Gn _ _ (fun v hv => by rw [hmV v hv])
    rw [hcongr]
    have hsc := negentPow_scale Gn WX (G.diffDist wY wZ)
    unfold negentPow at hsc; dsimp only at hsc
    rw [hsc, G.diffDist_sum wY wZ]
    have : WX * (WY * WZ) = W := by dsimp only [W, WX, WY, WZ]; grind
    rw [this]
  have hW_tot : sumNat Gn (fun u => sumNat Gn (fun v => G.jointDiffDist wX wY wZ u v)) = W := by
    rw [sumNat_congr Gn _ _ hmU, sumNat_mul_left, G.diffDist_sum wX wY]
    dsimp only [W, WX, WY, WZ]; grind
  rw [hNU, hNV, hW_tot] at hsub
  have hchain := Nat.le_trans hsub (Nat.mul_le_mul_left (W ^ W) hjoint_ub)
  by_cases hXZ0 : WX * WZ = 0
  · have hW0 : W = 0 := by dsimp only [W]; grind
    by_cases hX0 : WX = 0
    · have hwx0 : ∀ x ∈ Gn, wX x = 0 := fun x hx => by
        have hle : wX x ≤ WX := sumNat_pos_mem (f := wX) hx; omega
      have hd0 : ∀ d ∈ Gn, G.diffDist wX wY d = 0 := fun d _ => by
        unfold diffDist
        have h1 : ∀ x ∈ Gn, sumNat Gn (fun y => if G.sub x y = d then wX x * wY y else 0) = 0 := fun x hx => by
          rw [hwx0 x hx]; have := sumNat_congr Gn (fun y => if G.sub x y = d then 0 * wY y else 0) (fun _ => 0)
            (fun y _ => by split <;> simp); rw [this, sumNat_const, Nat.mul_zero]
        rw [sumNat_congr Gn _ _ h1, sumNat_const, Nat.mul_zero]
      have hN1 : negentPow Gn (G.diffDist wX wY) = 1 := by
        unfold negentPow
        rw [prodNat_congr Gn _ _ (fun d hd => by rw [hd0 d hd]), prodNat_const_one]
      rw [hN1, Nat.one_pow, hX0, Nat.pow_zero, Nat.one_mul, hW0, Nat.pow_zero, Nat.one_mul]
      exact Nat.mul_pos (Nat.pow_pos (negentPow_pos _ _)) (Nat.pow_pos (negentPow_pos _ _))
    · have hZ0 : WZ = 0 := by
        cases Nat.mul_eq_zero.mp hXZ0 with
        | inl h => exact absurd h hX0
        | inr h => exact h
      have hwz0 : ∀ z ∈ Gn, wZ z = 0 := fun z hz => by
        have hle : wZ z ≤ WZ := sumNat_pos_mem (f := wZ) hz; omega
      have hd0 : ∀ d ∈ Gn, G.diffDist wY wZ d = 0 := fun d _ => by
        unfold diffDist
        have h1 : ∀ y ∈ Gn, sumNat Gn (fun z => if G.sub y z = d then wY y * wZ z else 0) = 0 := fun y _ => by
          have := sumNat_congr Gn (fun z => if G.sub y z = d then wY y * wZ z else 0) (fun _ => 0)
            (fun z hz => by rw [hwz0 z hz]; split <;> simp)
          rw [this, sumNat_const, Nat.mul_zero]
        rw [sumNat_congr Gn _ _ h1, sumNat_const, Nat.mul_zero]
      have hN1 : negentPow Gn (G.diffDist wY wZ) = 1 := by
        unfold negentPow
        rw [prodNat_congr Gn _ _ (fun d hd => by rw [hd0 d hd]), prodNat_const_one]
      rw [hN1, Nat.one_pow, hZ0, Nat.pow_zero, Nat.one_mul, hW0, Nat.pow_zero, Nat.one_mul]
      exact Nat.mul_pos (Nat.pow_pos (negentPow_pos _ _)) (Nat.pow_pos (negentPow_pos _ _))
  · have hW_split : W ^ W = (WX * WZ) ^ W * WY ^ W := by
      have hW_eq : W = (WX * WZ) * WY := by dsimp only [W]; grind
      calc W ^ W = ((WX * WZ) * WY) ^ W := by rw [← hW_eq]
        _ = (WX * WZ) ^ W * WY ^ W := Nat.mul_pow _ _ _
    have hL_rew : WZ ^ W * (negentPow Gn (G.diffDist wX wY)) ^ WZ *
                  (WX ^ W * (negentPow Gn (G.diffDist wY wZ)) ^ WX) =
                  (WX * WZ) ^ W * ((negentPow Gn (G.diffDist wX wY)) ^ WZ *
                  (negentPow Gn (G.diffDist wY wZ)) ^ WX) := by
      rw [Nat.mul_pow]; grind
    have hR_rew : W ^ W * ((negentPow Gn (G.diffDist wX wZ)) ^ WY * (negentPow Gn wY) ^ (WX * WZ)) =
                  (WX * WZ) ^ W * (WY ^ W * (negentPow Gn (G.diffDist wX wZ)) ^ WY *
                  (negentPow Gn wY) ^ (WX * WZ)) := by
      rw [hW_split]; grind
    rw [hL_rew, hR_rew] at hchain
    exact Nat.le_of_mul_le_mul_left hchain (Nat.pow_pos (by omega))

/-- **ZERO-BOUNDARY SUBGROUP RIGIDITY (`S2-B`):**
    If `H : Nat → Bool` is a nonempty subgroup of `G`, then for uniform `U_H`,
    `diffDist U_H U_H d = |H|` for `d ∈ H` and `0` otherwise, yielding EXACT ZERO entropic
    self-distance: `N(U_H - U_H') = |H|^(|H|²)` (so `H(U_H - U_H') - H(U_H) = 0` identically)! -/
theorem subgroup_zero_entropic_ruzsa_distance (H : Nat → Bool)
    (h0 : H G.zero = true)
    (hsub : ∀ a < n, ∀ b < n, H a = true → H b = true → H (G.sub a b) = true) :
    let uH : Nat → Nat := fun x => if H x then 1 else 0
    let sz := sumNat (List.range n) uH
    negentPow (List.range n) (G.diffDist uH uH) = sz ^ (sz * sz) := by
  intro uH sz
  have hneg : ∀ a < n, H a = true → H (G.neg a) = true := fun a ha hHa => by
    have := hsub G.zero G.zero_lt a ha h0 hHa
    unfold sub at this; rwa [G.zero_add _ (G.neg_lt a ha)] at this
  have hadd : ∀ a < n, ∀ b < n, H a = true → H b = true → H (G.add a b) = true := fun a ha b hb hHa hHb => by
    have := hsub a ha (G.neg b) (G.neg_lt b hb) hHa (hneg b hb hHb)
    unfold sub at this; rwa [G.neg_neg hb] at this
  have hval : ∀ d ∈ List.range n, G.diffDist uH uH d = if H d then sz else 0 := by
    intro d hd
    have hdlt := List.mem_range.mp hd
    unfold diffDist
    by_cases hHd : H d = true
    · simp only [hHd, ↓reduceIte]
      have hinner : ∀ x ∈ List.range n,
          sumNat (List.range n) (fun y => if G.sub x y = d then uH x * uH y else 0) = uH x := by
        intro x hx
        have hxlt := List.mem_range.mp hx
        have hiff : ∀ y ∈ List.range n,
            (if G.sub x y = d then uH x * uH y else 0) =
            (if y = G.add (G.neg d) x then uH x * uH y else 0) := by
          intro y hy
          have hylt := List.mem_range.mp hy
          have heq : G.sub x y = d ↔ y = G.add (G.neg d) x := by
            constructor
            · intro h; subst h; exact (G.recover_y hxlt hylt).symm
            · intro h; subst h; exact G.sub_recover_y hxlt hdlt
          by_cases h : y = G.add (G.neg d) x
          · have h1 := heq.mpr h; simp only [h1, ↓reduceIte]; simp only [h, ↓reduceIte]
          · simp only [h, show G.sub x y ≠ d from fun h' => h (heq.mp h'), ↓reduceIte]
        rw [sumNat_congr _ _ _ hiff, sumNat_ite_unique (List.range n) List.nodup_range (G.add (G.neg d) x)
          (List.mem_range.mpr (G.add_lt _ (G.neg_lt d hdlt) x hxlt)) (fun y => uH x * uH y)]
        dsimp only [uH]
        cases hHx : H x
        · simp
        · have hHy : H (G.add (G.neg d) x) = true := hadd _ (G.neg_lt d hdlt) x hxlt (hneg d hdlt hHd) hHx
          simp [hHy]
      exact sumNat_congr _ _ _ hinner
    · simp only [hHd, Bool.false_eq_true, ↓reduceIte]
      have h0x : ∀ x ∈ List.range n,
          sumNat (List.range n) (fun y => if G.sub x y = d then uH x * uH y else 0) = 0 := by
        intro x hx
        have hxlt := List.mem_range.mp hx
        have h0y : sumNat (List.range n) (fun y => if G.sub x y = d then uH x * uH y else 0) =
                   sumNat (List.range n) (fun _ => 0) := by
          refine sumNat_congr _ _ _ (fun y hy => ?_)
          have hylt := List.mem_range.mp hy
          by_cases hxy : G.sub x y = d
          · simp only [hxy, ↓reduceIte]; dsimp only [uH]
            cases hHx : H x
            · simp
            · cases hHy : H y
              · simp
              · exfalso; have := hsub x hxlt y hylt hHx hHy; rw [hxy] at this; exact hHd this
          · simp [hxy]
        rw [h0y, sumNat_const, Nat.mul_zero]
      rw [sumNat_congr _ _ _ h0x, sumNat_const, Nat.mul_zero]
  unfold negentPow
  have hcongr : prodNat (List.range n) (fun d => (G.diffDist uH uH d) ^ (G.diffDist uH uH d)) =
                prodNat (List.range n) (fun d => sz ^ (uH d * sz)) := by
    refine prodNat_congr _ _ _ (fun d hd => ?_)
    rw [hval d hd]; dsimp only [uH]
    cases H d <;> simp
  rw [hcongr, prodNat_const_pow, sumNat_mul_right]

end FinGroup

/-! ### Part 3: Exact Sharp Extremal Additive Energy on `ℤ` (`3 E(A) ≤ 2|A|³ + |A|`) & `ℤ`-Boundary Leakage -/

/-- Exact additive energy `E(A) = |{(x, y, z, w) ∈ A⁴ : x + y = z + w}|`. -/
def addEnergyZ (A : List Int) : Nat :=
  sumNat A (fun x => sumNat A (fun y => sumNat A (fun z => sumNat A (fun w =>
    if x + y = z + w then 1 else 0))))

/-- Difference multiplicity `r_{A - A}(d) = |{(x, y) ∈ A² : x - y = d}|`. -/
def diffCountZ (A : List Int) (d : Int) : Nat :=
  sumNat A (fun x => sumNat A (fun y => if x - y = d then 1 else 0))

/-- Strictly increasing integer list (canonical sorted `Nodup` subset of `ℤ`). -/
def StrictlySorted : List Int → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => a < b ∧ StrictlySorted (b :: t)

theorem strictlySorted_head_lt {a : Int} {t : List Int} (hs : StrictlySorted (a :: t)) :
    ∀ x ∈ t, a < x := by
  induction t generalizing a with
  | nil => intro x hx; cases hx
  | cons b bs ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hbs
    · exact hs.1
    · have hlt := ih hs.2 x hbs; have h1 := hs.1; omega

theorem strictlySorted_tail {a : Int} {t : List Int} (hs : StrictlySorted (a :: t)) :
    StrictlySorted t := by
  cases t with
  | nil => trivial
  | cons _ _ => exact hs.2

theorem strictlySorted_nodup : ∀ {A : List Int}, StrictlySorted A → A.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => by simp
  | a :: b :: t, ⟨hab, hrest⟩ => by
    rw [List.nodup_cons]
    refine ⟨fun hmem => ?_, strictlySorted_nodup hrest⟩
    have hlt := strictlySorted_head_lt (show StrictlySorted (a :: b :: t) from ⟨hab, hrest⟩) a hmem
    omega

theorem sumNat_eq_card_le_one {A : List Int} (hnd : A.Nodup) (target : Int) :
    sumNat A (fun x => if x = target then 1 else 0) ≤ 1 := by
  induction A with
  | nil => simp [sumNat_nil]
  | cons a t ih =>
    rw [sumNat_cons]
    have ⟨ha, ht⟩ := List.nodup_cons.mp hnd
    by_cases heq : a = target
    · subst heq
      have h0 : sumNat t (fun x => if x = a then 1 else 0) = 0 := by
        have := sumNat_congr t (fun x => if x = a then 1 else 0) (fun _ => 0)
          (fun x hx => by simp [show x ≠ a from fun h => ha (h ▸ hx)])
        rw [this, sumNat_const, Nat.mul_zero]
      simp [h0]
    · simp [heq]; exact ih ht

/-- **EXACT SHARP EXTREMAL ADDITIVE ENERGY OF ANY SUBSET OF `ℤ` (`S2-C`):**
    For EVERY finite strictly sorted subset `A ⊂ ℤ`:
    `3 * E(A) ≤ 2 * |A|³ + |A|`!
    Proved unconditionally by induction removing the MINIMUM element `a` (the dual of `max A`!):
    when adding a strictly smaller minimum `a < t`, the incremental energy `E(a :: t) - E(t)`
    splits cleanly into 4-copy (`1`), 2-copy same-side (`0`, impossible since `2a < z + w`!),
    2-copy opposite-side (`4|t|`), and 1-copy (`4 * ∑_{z ∈ t} |{w ∈ t : w < z}| = 2|t|(|t|-1)`),
    summing to `≤ 2(|t|+1)² - 2(|t|+1) + 1`, whose exact telescope is `(2|A|³ + |A|) / 3`! -/
theorem exact_max_additive_energy_Z (A : List Int) (hs : StrictlySorted A) :
    3 * addEnergyZ A ≤ 2 * A.length ^ 3 + A.length := by
  induction A with
  | nil => simp [addEnergyZ, sumNat_nil]
  | cons a t ih =>
    have hts : StrictlySorted t := strictlySorted_tail hs
    have hlt : ∀ x ∈ t, a < x := strictlySorted_head_lt hs
    have htnd : t.Nodup := strictlySorted_nodup hts
    have hih := ih hts
    -- Expand `addEnergyZ (a :: t)` by splitting each of the 4 sums into `a` vs `t`!
    -- Wait: let `P x y z w := if x + y = z + w then 1 else 0`.
    let P : Int → Int → Int → Int → Nat := fun x y z w => if x + y = z + w then 1 else 0
    have h2same : ∀ z ∈ t, ∀ w ∈ t, P a a z w = 0 := fun z hz w hw => by
      dsimp only [P]; have := hlt z hz; have := hlt w hw; simp [show a + a ≠ z + w by omega]
    have h2same' : ∀ x ∈ t, ∀ y ∈ t, P x y a a = 0 := fun x hx y hy => by
      dsimp only [P]; have := hlt x hx; have := hlt y hy; simp [show x + y ≠ a + a by omega]
    have h3copy1 : ∀ w ∈ t, P a a a w = 0 := fun w hw => by
      dsimp only [P]; have := hlt w hw; simp [show a + a ≠ a + w by omega]
    have h3copy2 : ∀ z ∈ t, P a a z a = 0 := fun z hz => by
      dsimp only [P]; have := hlt z hz; simp [show a + a ≠ z + a by omega]
    have h3copy3 : ∀ y ∈ t, P a y a a = 0 := fun y hy => by
      dsimp only [P]; have := hlt y hy; simp [show a + y ≠ a + a by omega]
    have h3copy4 : ∀ x ∈ t, P x a a a = 0 := fun x hx => by
      dsimp only [P]; have := hlt x hx; simp [show x + a ≠ a + a by omega]
    have hdiag : sumNat t (fun y => sumNat t (fun w => P a y a w)) = t.length := by
      have h1 : ∀ y ∈ t, sumNat t (fun w => P a y a w) = 1 := fun y hy => by
        have hc : sumNat t (fun w => P a y a w) = sumNat t (fun w => if w = y then 1 else 0) :=
          sumNat_congr t _ _ (fun w _ => by dsimp only [P]; by_cases h : w = y <;> simp [h]; omega)
        rw [hc]
        exact sumNat_ite_unique t htnd y hy (fun _ => 1)
      rw [sumNat_congr t _ _ h1, sumNat_const, Nat.mul_one]
    -- The key 1-copy bound: `∑_{y, z, w ∈ t} [a + y = z + w] ≤ |t| * (|t| - 1) / 2`!
    -- Wait: if `a + y = z + w` with `y, z, w ∈ t` and `a < z, a < w`, then `y = z + w - a > z` AND `y > w`!
    -- Even better: for fixed `z ∈ t` and `w ∈ t`: `a + y = z + w` has AT MOST ONE `y ∈ t`, AND requires `z < y` AND `w < y`!
    -- Actually fix `y ∈ t` and `z ∈ t`: `w = a + y - z < y` (since `a < z`), so `z < y`!
    -- Wait: for fixed `y ∈ t`, how many `(z, w) ∈ t × t` satisfy `z + w = a + y`?
    -- Since `a < w`, we MUST have `z < y`! And for each `z ∈ t` with `z < y`, `w = a + y - z` is UNIQUELY determined in `t`!
    -- So the count is `≤ |{(z, y) ∈ t × t : z < y}| = |t| * (|t| - 1) / 2`!!
    -- Multiply by 2 to avoid division: `2 * ∑_{y,z,w ∈ t} P a y z w ≤ t.length * (t.length - 1)`!
    have h1copy : 2 * sumNat t (fun y => sumNat t (fun z => sumNat t (fun w => P a y z w))) ≤
                  t.length * (t.length - 1) := by
      -- For each `y, z ∈ t`, `sumNat t (fun w => P a y z w) ≤ if z < y then 1 else 0`!
      have hle_lt : sumNat t (fun y => sumNat t (fun z => sumNat t (fun w => P a y z w))) ≤
                    sumNat t (fun y => sumNat t (fun z => if z < y then 1 else 0)) := by
        refine sumNat_le_sumNat t _ _ (fun y _ => sumNat_le_sumNat t _ _ (fun z hz => ?_))
        by_cases hzy : z < y
        · simp only [hzy, ↓reduceIte]
          have hc : sumNat t (fun w => P a y z w) = sumNat t (fun w => if w = a + y - z then 1 else 0) :=
            sumNat_congr t _ _ (fun w _ => ite_iff_eq (show a + y = z + w ↔ w = a + y - z by omega) 1 0)
          rw [hc]; exact sumNat_eq_card_le_one htnd (a + y - z)
        · simp only [hzy, ↓reduceIte]
          have h0 : sumNat t (fun w => P a y z w) = sumNat t (fun _ => 0) :=
            sumNat_congr t _ _ (fun w hw => by
              dsimp only [P]; have := hlt w hw; simp [show a + y ≠ z + w by omega])
          rw [h0, sumNat_const, Nat.mul_zero]; exact Nat.le_refl 0
      -- Compute `2 * ∑_{y ∈ t} ∑_{z ∈ t} [z < y] = |t| * (|t| - 1)` for any `Nodup` list `t`!
      have hlt_pairs : ∀ (L : List Int), L.Nodup →
          2 * sumNat L (fun y => sumNat L (fun z => if z < y then 1 else 0)) = L.length * (L.length - 1) := by
        intro L hL
        have hsum_all : sumNat L (fun y => sumNat L (fun z => if z < y then 1 else 0)) +
                        sumNat L (fun y => sumNat L (fun z => if y < z then 1 else 0)) +
                        sumNat L (fun y => sumNat L (fun z => if y = z then 1 else 0)) =
                        L.length * L.length := by
          rw [← sumNat_add, ← sumNat_add]
          have h1 : ∀ y ∈ L,
              sumNat L (fun z => if z < y then 1 else 0) +
              sumNat L (fun z => if y < z then 1 else 0) +
              sumNat L (fun z => if y = z then 1 else 0) = L.length := fun y _ => by
            rw [← sumNat_add, ← sumNat_add]
            have htri : sumNat L (fun z => (if z < y then 1 else 0) + (if y < z then 1 else 0) + (if y = z then 1 else 0)) =
                        sumNat L (fun _ => 1) :=
              sumNat_congr L _ _ (fun z _ => by
                by_cases h1 : z < y
                · simp [h1, show ¬ (y < z) by omega, show y ≠ z by omega]
                · by_cases h2 : y < z
                  · simp [h1, h2, show y ≠ z by omega]
                  · simp [show y = z by omega])
            rw [htri, sumNat_const, Nat.mul_one]
          rw [sumNat_congr L _ _ h1, sumNat_const]
        have hswap_lt : sumNat L (fun y => sumNat L (fun z => if y < z then 1 else 0)) =
                        sumNat L (fun y => sumNat L (fun z => if z < y then 1 else 0)) :=
          sumNat_swap L L (fun y z => if y < z then 1 else 0)
        have hdiag_L : sumNat L (fun y => sumNat L (fun z => if y = z then 1 else 0)) = L.length := by
          have h1 : ∀ y ∈ L, sumNat L (fun z => if y = z then 1 else 0) = 1 := fun y hy => by
            have hc : sumNat L (fun z => if y = z then 1 else 0) = sumNat L (fun z => if z = y then 1 else 0) :=
              sumNat_congr L _ _ (fun z _ => ite_eq_comm _ _ _ _)
            rw [hc]; exact sumNat_ite_unique L hL y hy (fun _ => 1)
          rw [sumNat_congr L _ _ h1, sumNat_const, Nat.mul_one]
        rw [hswap_lt, hdiag_L] at hsum_all
        cases hlen : L.length with
        | zero => rw [hlen] at hsum_all; omega
        | succ m =>
          rw [hlen] at hsum_all
          have hsub : m + 1 - 1 = m := by omega
          have hmul : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by rw [Nat.mul_succ]
          rw [hsub]; omega
      have heq_t := hlt_pairs t htnd
      omega
    -- Symmetry of all 4 one-copy and 4 two-copy-opposite terms:
    have hP_comm12 : ∀ x y z w : Int, P x y z w = P y x z w := fun x y z w => by
      dsimp only [P]; simp [Int.add_comm x y]
    have hP_comm34 : ∀ x y z w : Int, P x y z w = P x y w z := fun x y z w => by
      dsimp only [P]; simp [Int.add_comm z w]
    have hP_sym : ∀ x y z w : Int, P x y z w = P z w x y := fun x y z w => by
      dsimp only [P]; by_cases h : x + y = z + w <;> simp [h, eq_comm]
    -- Expand `addEnergyZ (a :: t)` cleanly into `addEnergyZ t + 1 + 4 * t.length + 4 * (1-copy)`!
    have hexpand : addEnergyZ (a :: t) =
        addEnergyZ t + 1 + 4 * t.length +
        4 * sumNat t (fun y => sumNat t (fun z => sumNat t (fun w => P a y z w))) := by
      let S1 := sumNat t (fun y => sumNat t (fun z => sumNat t (fun w => P a y z w)))
      have hzero1 : sumNat t (fun w => P a a a w) = 0 := by
        rw [sumNat_congr t _ _ h3copy1, sumNat_const, Nat.mul_zero]
      have hzero2 : sumNat t (fun z => P a a z a) = 0 := by
        rw [sumNat_congr t _ _ h3copy2, sumNat_const, Nat.mul_zero]
      have hzero3 : sumNat t (fun y => P a y a a) = 0 := by
        rw [sumNat_congr t _ _ h3copy3, sumNat_const, Nat.mul_zero]
      have hzero4 : sumNat t (fun x => P x a a a) = 0 := by
        rw [sumNat_congr t _ _ h3copy4, sumNat_const, Nat.mul_zero]
      have hzero_same1 : sumNat t (fun z => sumNat t (fun w => P a a z w)) = 0 := by
        have h1 : ∀ z ∈ t, sumNat t (fun w => P a a z w) = 0 := fun z hz => by
          rw [sumNat_congr t _ _ (h2same z hz), sumNat_const, Nat.mul_zero]
        rw [sumNat_congr t _ _ h1, sumNat_const, Nat.mul_zero]
      have hzero_same2 : sumNat t (fun x => sumNat t (fun y => P x y a a)) = 0 := by
        have h1 : ∀ x ∈ t, sumNat t (fun y => P x y a a) = 0 := fun x hx => by
          rw [sumNat_congr t _ _ (h2same' x hx), sumNat_const, Nat.mul_zero]
        rw [sumNat_congr t _ _ h1, sumNat_const, Nat.mul_zero]
      have hd2 : sumNat t (fun y => sumNat t (fun z => P a y z a)) = t.length := by
        rw [← hdiag]; exact sumNat_congr t _ _ (fun y _ => sumNat_congr t _ _ (fun z _ => hP_comm34 a y z a))
      have hd3 : sumNat t (fun x => sumNat t (fun w => P x a a w)) = t.length := by
        rw [← hdiag]; exact sumNat_congr t _ _ (fun x _ => sumNat_congr t _ _ (fun w _ => hP_comm12 x a a w))
      have hd4 : sumNat t (fun x => sumNat t (fun z => P x a z a)) = t.length := by
        rw [← hdiag]; exact sumNat_congr t _ _ (fun x _ => sumNat_congr t _ _ (fun z _ => by
          rw [hP_comm12, hP_comm34]))
      have hs2 : sumNat t (fun x => sumNat t (fun z => sumNat t (fun w => P x a z w))) = S1 :=
        sumNat_congr t _ _ (fun x _ => sumNat_congr t _ _ (fun z _ => sumNat_congr t _ _ (fun w _ => hP_comm12 x a z w)))
      have hs3 : sumNat t (fun x => sumNat t (fun y => sumNat t (fun w => P x y a w))) = S1 := by
        have hsw : sumNat t (fun x => sumNat t (fun y => sumNat t (fun w => P x y a w))) =
                   sumNat t (fun w => sumNat t (fun x => sumNat t (fun y => P a w x y))) := by
          have h1 : ∀ x ∈ t, sumNat t (fun y => sumNat t (fun w => P x y a w)) =
                    sumNat t (fun w => sumNat t (fun y => P a w x y)) := fun x _ => by
            rw [sumNat_swap]
            exact sumNat_congr t _ _ (fun w _ => sumNat_congr t _ _ (fun y _ => hP_sym x y a w))
          rw [sumNat_congr t _ _ h1, sumNat_swap]
        exact hsw
      have hs4 : sumNat t (fun x => sumNat t (fun y => sumNat t (fun z => P x y z a))) = S1 := by
        rw [← hs3]
        exact sumNat_congr t _ _ (fun x _ => sumNat_congr t _ _ (fun y _ => sumNat_congr t _ _ (fun z _ => hP_comm34 x y z a)))
      -- Expand all 4 `sumNat (a :: t)` using `sumNat_cons` + `sumNat_add`!
      change sumNat (a :: t) (fun x => sumNat (a :: t) (fun y => sumNat (a :: t) (fun z => sumNat (a :: t) (fun w => P x y z w)))) = _
      simp only [sumNat_cons, sumNat_add]
      have hPaaaa : P a a a a = 1 := by dsimp only [P]; simp
      rw [hPaaaa, hzero1, hzero2, hzero3, hzero4, hzero_same1, hzero_same2,
          hdiag, hd2, hd3, hd4, hs2, hs3, hs4]
      change 1 + 0 + (0 + 0) + (0 + t.length + (t.length + S1)) +
             (0 + t.length + (t.length + S1) + (0 + S1 + (S1 + addEnergyZ t))) =
             addEnergyZ t + 1 + 4 * t.length + 4 * S1
      omega
    -- Combine `hexpand`, `h1copy`, and `hih`!
    rw [hexpand, List.length_cons]
    have hdiff : 2 * (t.length + 1) ^ 3 + (t.length + 1) =
                 (2 * t.length ^ 3 + t.length) + 3 * (1 + 4 * t.length + 2 * (t.length * (t.length - 1))) := by
      cases htlen : t.length with
      | zero => simp
      | succ m =>
        have h1 : (m + 1) - 1 = m := by omega
        rw [h1]
        have hp1 : (m + 1 + 1) ^ 3 = (m + 1 + 1) * ((m + 1 + 1) * (m + 1 + 1)) := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; grind
        have hp2 : (m + 1) ^ 3 = (m + 1) * ((m + 1) * (m + 1)) := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; grind
        rw [hp1, hp2]; grind
    omega

/-- Exact identity `E(A) = ∑_{d ∈ D} (r_{A - A}(d))²` when `D` is a `Nodup` list covering `A - A`. -/
theorem addEnergyZ_eq_sum_diffCount_sq (A D : List Int) (hDnd : D.Nodup)
    (hDcov : ∀ x ∈ A, ∀ y ∈ A, x - y ∈ D) :
    addEnergyZ A = sumNat D (fun d => diffCountZ A d * diffCountZ A d) := by
  unfold addEnergyZ diffCountZ
  have hsq : ∀ d : Int,
      sumNat A (fun x => sumNat A (fun y => if x - y = d then 1 else 0)) *
      sumNat A (fun z => sumNat A (fun w => if z - w = d then 1 else 0)) =
      sumNat A (fun x => sumNat A (fun y => sumNat A (fun z => sumNat A (fun w =>
        if x - y = d ∧ z - w = d then 1 else 0)))) := by
    intro d
    rw [← sumNat_mul_right]
    refine sumNat_congr A _ _ (fun x _ => ?_)
    rw [← sumNat_mul_right]
    refine sumNat_congr A _ _ (fun y _ => ?_)
    rw [← sumNat_mul_left]
    refine sumNat_congr A _ _ (fun z _ => ?_)
    rw [← sumNat_mul_left]
    refine sumNat_congr A _ _ (fun w _ => ?_)
    by_cases h1 : x - y = d <;> by_cases h2 : z - w = d <;> simp [h1, h2]
  rw [sumNat_congr D _ _ (fun d _ => hsq d)]
  -- Pull `D` all the way inside and collapse to `if x - y = z - w then 1 else 0`!
  have hrhs_coll :
      sumNat D (fun d => sumNat A (fun x => sumNat A (fun y => sumNat A (fun z => sumNat A (fun w =>
        if x - y = d ∧ z - w = d then 1 else 0))))) =
      sumNat A (fun x => sumNat A (fun y => sumNat A (fun z => sumNat A (fun w =>
        if x - y = z - w then 1 else 0)))) := by
    rw [sumNat_swap]
    refine sumNat_congr A _ _ (fun x hx => ?_)
    rw [sumNat_swap]
    refine sumNat_congr A _ _ (fun y hy => ?_)
    rw [sumNat_swap]
    refine sumNat_congr A _ _ (fun z _ => ?_)
    rw [sumNat_swap]
    refine sumNat_congr A _ _ (fun w _ => ?_)
    have hcongr : sumNat D (fun d => if x - y = d ∧ z - w = d then 1 else 0) =
                  sumNat D (fun d => if d = x - y then (if x - y = z - w then 1 else 0) else 0) := by
      refine sumNat_congr D _ _ (fun d _ => ?_)
      by_cases h1 : d = x - y
      · subst h1; by_cases h2 : x - y = z - w <;> simp [h2, eq_comm]
      · simp [h1, show x - y ≠ d from fun h => h1 h.symm]
    rw [hcongr]
    exact sumNat_ite_unique D hDnd (x - y) (hDcov x hx y hy) _
  rw [hrhs_coll]
  -- Re-index `(y, z, w) ↦ (w, z, y)` inside `x` so `x + y = z + w ↔ x - w = z - y`!
  refine sumNat_congr A _ _ (fun x _ => ?_)
  have h1 : sumNat A (fun y => sumNat A (fun z => sumNat A (fun w => if x + y = z + w then 1 else 0))) =
            sumNat A (fun y => sumNat A (fun w => sumNat A (fun z => if x + y = z + w then 1 else 0))) :=
    sumNat_congr A _ _ (fun y _ => sumNat_swap A A _)
  rw [h1, sumNat_swap]
  refine sumNat_congr A _ _ (fun w _ => ?_)
  rw [sumNat_swap]
  refine sumNat_congr A _ _ (fun z _ => sumNat_congr A _ _ (fun y _ => ?_))
  by_cases h : x + y = z + w <;> simp [h, show x - w = z - y ↔ x + y = z + w by omega]

/-- Arithmetic progression `a0, a0 + step, ..., a0 + (k - 1) * step`. -/
def apList (a0 step : Int) (k : Nat) : List Int :=
  (List.range k).map (fun (i : Nat) => a0 + (i : Int) * step)

theorem apList_zero (a0 step : Int) : apList a0 step 0 = [] := rfl

theorem apList_succ_cons (a0 step : Int) (k : Nat) :
    apList a0 step (k + 1) = a0 :: apList (a0 + step) step k := by
  unfold apList
  have hrange : List.range (k + 1) = 0 :: (List.range k).map (· + 1) := by
    induction k with
    | zero => rfl
    | succ m ih =>
      calc List.range (m + 1 + 1) = List.range (m + 1) ++ [m + 1] := List.range_succ
        _ = (0 :: (List.range m).map (· + 1)) ++ [m + 1] := by rw [ih]
        _ = 0 :: ((List.range m).map (· + 1) ++ [(m + 1)]) := rfl
        _ = 0 :: (List.range m ++ [m]).map (· + 1) := by rw [List.map_append, List.map_singleton]
        _ = 0 :: (List.range (m + 1)).map (· + 1) := by rw [← List.range_succ]
  rw [hrange, List.map_cons, List.map_map]
  simp only [Int.natCast_zero, Int.zero_mul, Int.add_zero]
  congr 1
  refine List.map_congr_left (fun i _ => ?_)
  dsimp only [Function.comp]
  rw [Int.natCast_add, Int.natCast_one]; grind

theorem apList_length (a0 step : Int) (k : Nat) : (apList a0 step k).length = k := by
  unfold apList; simp

theorem apList_strictlySorted (a0 step : Int) (hstep : 0 < step) :
    ∀ k : Nat, StrictlySorted (apList a0 step k) := by
  intro k
  induction k generalizing a0 with
  | zero => simp [apList_zero, StrictlySorted]
  | succ m ih =>
    cases m with
    | zero =>
      rw [apList_succ_cons, apList_zero]
      trivial
    | succ j =>
      rw [apList_succ_cons, apList_succ_cons]
      refine ⟨by omega, ?_⟩
      rw [← apList_succ_cons]
      exact ih (a0 + step)

/-- **SHARPNESS WITNESS FOR `exact_max_additive_energy_Z` (`S2-C'`):**
    Every arithmetic progression `AP(a0, step, k)` (`step > 0`) attains the EXACT upper bound
    `3 * E(AP_k) = 2 * k³ + k` for ALL `k : Nat`! -/
theorem ap_attains_max_additive_energy_Z (a0 step : Int) (hstep : 0 < step) :
    ∀ k : Nat, 3 * addEnergyZ (apList a0 step k) = 2 * k ^ 3 + k := by
  intro k
  induction k generalizing a0 with
  | zero => simp [apList_zero, addEnergyZ, sumNat_nil]
  | succ m ih =>
    rw [apList_succ_cons]
    let t := apList (a0 + step) step m
    have htlen : t.length = m := apList_length (a0 + step) step m
    have hts : StrictlySorted t := apList_strictlySorted (a0 + step) step hstep m
    have htnd : t.Nodup := strictlySorted_nodup hts
    have hlt : ∀ x ∈ t, a0 < x := by
      intro x hx
      simp only [t, apList, List.mem_map, List.mem_range] at hx
      obtain ⟨i, _, rfl⟩ := hx
      have hi : (0 : Int) ≤ (i : Int) * step := Int.mul_nonneg (Int.natCast_nonneg i) (by omega)
      omega
    let P : Int → Int → Int → Int → Nat := fun x y z w => if x + y = z + w then 1 else 0
    have h2same : ∀ z ∈ t, ∀ w ∈ t, P a0 a0 z w = 0 := fun z hz w hw => by
      dsimp only [P]; have := hlt z hz; have := hlt w hw; simp [show a0 + a0 ≠ z + w by omega]
    have h2same' : ∀ x ∈ t, ∀ y ∈ t, P x y a0 a0 = 0 := fun x hx y hy => by
      dsimp only [P]; have := hlt x hx; have := hlt y hy; simp [show x + y ≠ a0 + a0 by omega]
    have h3copy1 : ∀ w ∈ t, P a0 a0 a0 w = 0 := fun w hw => by
      dsimp only [P]; have := hlt w hw; simp [show a0 + a0 ≠ a0 + w by omega]
    have h3copy2 : ∀ z ∈ t, P a0 a0 z a0 = 0 := fun z hz => by
      dsimp only [P]; have := hlt z hz; simp [show a0 + a0 ≠ z + a0 by omega]
    have h3copy3 : ∀ y ∈ t, P a0 y a0 a0 = 0 := fun y hy => by
      dsimp only [P]; have := hlt y hy; simp [show a0 + y ≠ a0 + a0 by omega]
    have h3copy4 : ∀ x ∈ t, P x a0 a0 a0 = 0 := fun x hx => by
      dsimp only [P]; have := hlt x hx; simp [show x + a0 ≠ a0 + a0 by omega]
    have hdiag : sumNat t (fun y => sumNat t (fun w => P a0 y a0 w)) = m := by
      have h1 : ∀ y ∈ t, sumNat t (fun w => P a0 y a0 w) = 1 := fun y hy => by
        have hc : sumNat t (fun w => P a0 y a0 w) = sumNat t (fun w => if w = y then 1 else 0) :=
          sumNat_congr t _ _ (fun w _ => by dsimp only [P]; by_cases h : w = y <;> simp [h]; omega)
        rw [hc]; exact sumNat_ite_unique t htnd y hy (fun _ => 1)
      rw [sumNat_congr t _ _ h1, sumNat_const, Nat.mul_one, htlen]
    -- Exact 1-copy count on an AP: EVERY pair `(z, y) ∈ t × t` with `z < y` hits a UNIQUE `w ∈ t`!
    have h1copy_eq : 2 * sumNat t (fun y => sumNat t (fun z => sumNat t (fun w => P a0 y z w))) =
                     m * (m - 1) := by
      have heq_lt : sumNat t (fun y => sumNat t (fun z => sumNat t (fun w => P a0 y z w))) =
                    sumNat t (fun y => sumNat t (fun z => if z < y then 1 else 0)) := by
        refine sumNat_congr t _ _ (fun y hy => sumNat_congr t _ _ (fun z hz => ?_))
        simp only [t, apList, List.mem_map, List.mem_range] at hy hz
        obtain ⟨j, hj, rfl⟩ := hy
        obtain ⟨i, hi, rfl⟩ := hz
        by_cases hij : a0 + step + (i : Int) * step < a0 + step + (j : Int) * step
        · simp only [hij, ↓reduceIte]
          have hij_nat : i < j := by
            by_cases h : i < j
            · exact h
            · exfalso
              have hge : (j : Int) ≤ (i : Int) := by omega
              have := Int.mul_le_mul_of_nonneg_right hge (by omega : (0 : Int) ≤ step)
              omega
          have hw_mem : a0 + (a0 + step + (j : Int) * step) - (a0 + step + (i : Int) * step) ∈ t := by
            simp only [t, apList, List.mem_map, List.mem_range]
            refine ⟨j - i - 1, by omega, ?_⟩
            have hcast : ((j - i - 1 : Nat) : Int) = (j : Int) - (i : Int) - 1 := by omega
            rw [hcast]; grind
          have hc : sumNat t (fun w => P a0 (a0 + step + (j : Int) * step) (a0 + step + (i : Int) * step) w) =
                    sumNat t (fun w => if w = a0 + (a0 + step + (j : Int) * step) - (a0 + step + (i : Int) * step) then 1 else 0) :=
            sumNat_congr t _ _ (fun w _ => ite_iff_eq (show a0 + (a0 + step + (j : Int) * step) = a0 + step + (i : Int) * step + w ↔ w = a0 + (a0 + step + (j : Int) * step) - (a0 + step + (i : Int) * step) by omega) 1 0)
          rw [hc]
          exact sumNat_ite_unique t htnd _ hw_mem (fun _ => 1)
        · simp only [hij, ↓reduceIte]
          have h0 : sumNat t (fun w => P a0 (a0 + step + (j : Int) * step) (a0 + step + (i : Int) * step) w) =
                    sumNat t (fun _ => 0) :=
            sumNat_congr t _ _ (fun w hw => by
              dsimp only [P]; have := hlt w hw
              simp [show a0 + (a0 + step + (j : Int) * step) ≠ a0 + step + (i : Int) * step + w by omega])
          rw [h0, sumNat_const, Nat.mul_zero]
      rw [heq_lt]
      -- Same exact `2 * ∑ [z < y] = m * (m - 1)` identity on `Nodup` list `t`!
      have hsum_all : sumNat t (fun y => sumNat t (fun z => if z < y then 1 else 0)) +
                      sumNat t (fun y => sumNat t (fun z => if y < z then 1 else 0)) +
                      sumNat t (fun y => sumNat t (fun z => if y = z then 1 else 0)) = m * m := by
        rw [← sumNat_add, ← sumNat_add]
        have h1 : ∀ y ∈ t,
            sumNat t (fun z => if z < y then 1 else 0) +
            sumNat t (fun z => if y < z then 1 else 0) +
            sumNat t (fun z => if y = z then 1 else 0) = m := fun y _ => by
          rw [← sumNat_add, ← sumNat_add]
          have htri : sumNat t (fun z => (if z < y then 1 else 0) + (if y < z then 1 else 0) + (if y = z then 1 else 0)) =
                      sumNat t (fun _ => 1) :=
            sumNat_congr t _ _ (fun z _ => by
              by_cases h1 : z < y
              · simp [h1, show ¬ (y < z) by omega, show y ≠ z by omega]
              · by_cases h2 : y < z
                · simp [h1, h2, show y ≠ z by omega]
                · simp [show y = z by omega])
          rw [htri, sumNat_const, Nat.mul_one, htlen]
        rw [sumNat_congr t _ _ h1, sumNat_const, htlen]
      have hswap_lt : sumNat t (fun y => sumNat t (fun z => if y < z then 1 else 0)) =
                      sumNat t (fun y => sumNat t (fun z => if z < y then 1 else 0)) :=
        sumNat_swap t t (fun y z => if y < z then 1 else 0)
      have hdiag_t : sumNat t (fun y => sumNat t (fun z => if y = z then 1 else 0)) = m := by
        have h1 : ∀ y ∈ t, sumNat t (fun z => if y = z then 1 else 0) = 1 := fun y hy => by
          have hc : sumNat t (fun z => if y = z then 1 else 0) = sumNat t (fun z => if z = y then 1 else 0) :=
            sumNat_congr t _ _ (fun z _ => ite_eq_comm _ _ _ _)
          rw [hc]; exact sumNat_ite_unique t htnd y hy (fun _ => 1)
        rw [sumNat_congr t _ _ h1, sumNat_const, Nat.mul_one, htlen]
      rw [hswap_lt, hdiag_t] at hsum_all
      cases m with
      | zero => omega
      | succ j =>
        have hsub : j + 1 - 1 = j := by omega
        have hmul : (j + 1) * (j + 1) = (j + 1) * j + (j + 1) := by rw [Nat.mul_succ]
        rw [hsub]; omega
    -- Same exact expansion of `addEnergyZ (a0 :: t)`!
    have hP_comm12 : ∀ x y z w : Int, P x y z w = P y x z w := fun x y z w => by dsimp only [P]; simp [Int.add_comm x y]
    have hP_comm34 : ∀ x y z w : Int, P x y z w = P x y w z := fun x y z w => by dsimp only [P]; simp [Int.add_comm z w]
    have hP_sym : ∀ x y z w : Int, P x y z w = P z w x y := fun x y z w => by
      dsimp only [P]; by_cases h : x + y = z + w <;> simp [h, eq_comm]
    have hexpand : addEnergyZ (a0 :: t) =
        addEnergyZ t + 1 + 4 * m +
        4 * sumNat t (fun y => sumNat t (fun z => sumNat t (fun w => P a0 y z w))) := by
      let S1 := sumNat t (fun y => sumNat t (fun z => sumNat t (fun w => P a0 y z w)))
      have hzero1 : sumNat t (fun w => P a0 a0 a0 w) = 0 := by rw [sumNat_congr t _ _ h3copy1, sumNat_const, Nat.mul_zero]
      have hzero2 : sumNat t (fun z => P a0 a0 z a0) = 0 := by rw [sumNat_congr t _ _ h3copy2, sumNat_const, Nat.mul_zero]
      have hzero3 : sumNat t (fun y => P a0 y a0 a0) = 0 := by rw [sumNat_congr t _ _ h3copy3, sumNat_const, Nat.mul_zero]
      have hzero4 : sumNat t (fun x => P x a0 a0 a0) = 0 := by rw [sumNat_congr t _ _ h3copy4, sumNat_const, Nat.mul_zero]
      have hzero_same1 : sumNat t (fun z => sumNat t (fun w => P a0 a0 z w)) = 0 := by
        have h1 : ∀ z ∈ t, sumNat t (fun w => P a0 a0 z w) = 0 := fun z hz => by
          rw [sumNat_congr t _ _ (h2same z hz), sumNat_const, Nat.mul_zero]
        rw [sumNat_congr t _ _ h1, sumNat_const, Nat.mul_zero]
      have hzero_same2 : sumNat t (fun x => sumNat t (fun y => P x y a0 a0)) = 0 := by
        have h1 : ∀ x ∈ t, sumNat t (fun y => P x y a0 a0) = 0 := fun x hx => by
          rw [sumNat_congr t _ _ (h2same' x hx), sumNat_const, Nat.mul_zero]
        rw [sumNat_congr t _ _ h1, sumNat_const, Nat.mul_zero]
      have hd2 : sumNat t (fun y => sumNat t (fun z => P a0 y z a0)) = m := by
        rw [← hdiag]; exact sumNat_congr t _ _ (fun y _ => sumNat_congr t _ _ (fun z _ => hP_comm34 a0 y z a0))
      have hd3 : sumNat t (fun x => sumNat t (fun w => P x a0 a0 w)) = m := by
        rw [← hdiag]; exact sumNat_congr t _ _ (fun x _ => sumNat_congr t _ _ (fun w _ => hP_comm12 x a0 a0 w))
      have hd4 : sumNat t (fun x => sumNat t (fun z => P x a0 z a0)) = m := by
        rw [← hdiag]; exact sumNat_congr t _ _ (fun x _ => sumNat_congr t _ _ (fun z _ => by rw [hP_comm12, hP_comm34]))
      have hs2 : sumNat t (fun x => sumNat t (fun z => sumNat t (fun w => P x a0 z w))) = S1 :=
        sumNat_congr t _ _ (fun x _ => sumNat_congr t _ _ (fun z _ => sumNat_congr t _ _ (fun w _ => hP_comm12 x a0 z w)))
      have hs3 : sumNat t (fun x => sumNat t (fun y => sumNat t (fun w => P x y a0 w))) = S1 := by
        have h1 : ∀ x ∈ t, sumNat t (fun y => sumNat t (fun w => P x y a0 w)) =
                  sumNat t (fun w => sumNat t (fun y => P a0 w x y)) := fun x _ => by
          rw [sumNat_swap]
          exact sumNat_congr t _ _ (fun w _ => sumNat_congr t _ _ (fun y _ => hP_sym x y a0 w))
        rw [sumNat_congr t _ _ h1, sumNat_swap]
      have hs4 : sumNat t (fun x => sumNat t (fun y => sumNat t (fun z => P x y z a0))) = S1 := by
        rw [← hs3]
        exact sumNat_congr t _ _ (fun x _ => sumNat_congr t _ _ (fun y _ => sumNat_congr t _ _ (fun z _ => hP_comm34 x y z a0)))
      change sumNat (a0 :: t) (fun x => sumNat (a0 :: t) (fun y => sumNat (a0 :: t) (fun z => sumNat (a0 :: t) (fun w => P x y z w)))) = _
      simp only [sumNat_cons, sumNat_add]
      have hPaaaa : P a0 a0 a0 a0 = 1 := by dsimp only [P]; simp
      rw [hPaaaa, hzero1, hzero2, hzero3, hzero4, hzero_same1, hzero_same2,
          hdiag, hd2, hd3, hd4, hs2, hs3, hs4]
      change 1 + 0 + (0 + 0) + (0 + m + (m + S1)) +
             (0 + m + (m + S1) + (0 + S1 + (S1 + addEnergyZ t))) =
             addEnergyZ t + 1 + 4 * m + 4 * S1
      omega
    have hih := ih (a0 + step)
    have hdiff : 2 * (m + 1) ^ 3 + (m + 1) =
                 (2 * m ^ 3 + m) + 3 * (1 + 4 * m + 2 * (m * (m - 1))) := by
      cases m with
      | zero => simp
      | succ j =>
        have h1 : (j + 1) - 1 = j := by omega
        rw [h1]
        have hp1 : (j + 1 + 1) ^ 3 = (j + 1 + 1) * ((j + 1 + 1) * (j + 1 + 1)) := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; grind
        have hp2 : (j + 1) ^ 3 = (j + 1) * ((j + 1) * (j + 1)) := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; grind
        rw [hp1, hp2]; grind
    dsimp only [t] at hexpand h1copy_eq
    rw [hexpand]; omega

/-- **UNIVERSAL `ℤ`-BOUNDARY SHANNON ENTROPY LEAKAGE THEOREM (`S2-D` — ZERO LOGS, ALL FINITE `A ⊂ ℤ`):**
    For EVERY strictly sorted finite subset `A ⊂ ℤ` with `k = |A|` and any `Nodup` support `D ⊇ A - A`:
    1. **Sharp Energy-Shannon Bound:**
       `(3 * k²)^(k²) * N(U_A - U_A') ≤ (2 * k³ + k)^(k²)`
       (i.e. `H(U_A - U_A') - H(U_A) ≥ log₂(3k² / (2k² + 1)) → log₂(3/2) ≈ 0.58496 bits`), AND
    2. **Universal Uniform `log₂(4/3)` Leakage for ALL `|A| ≥ 2`:**
       `4^(k²) * N(U_A - U_A') ≤ (3 * k)^(k²)`
       (i.e. `H(U_A - U_A') - H(U_A) ≥ log₂(4/3) ≈ 0.41504 bits` for EVERY `A ⊂ ℤ` of size `≥ 2`!),
    in sharp contrast with `subgroup_zero_entropic_ruzsa_distance`, where finite subgroups
    `H ⊆ 𝔽_pⁿ` satisfy `N(U_H - U_H') = |H|^(|H|²)` (ZERO bits of boundary leakage)! -/
theorem z_boundary_shannon_entropy_leakage_all_sets (A D : List Int)
    (hs : StrictlySorted A) (hDnd : D.Nodup) (hDcov : ∀ x ∈ A, ∀ y ∈ A, x - y ∈ D) :
    let k := A.length
    (3 * (k * k)) ^ (k * k) * negentPow D (diffCountZ A) ≤ (2 * k ^ 3 + k) ^ (k * k) ∧
    (2 ≤ k → 4 ^ (k * k) * negentPow D (diffCountZ A) ≤ (3 * k) ^ (k * k)) := by
  intro k
  -- Total mass of `diffCountZ A` over `D` equals `k * k`:
  have hsum_w : sumNat D (diffCountZ A) = k * k := by
    unfold diffCountZ
    rw [sumNat_swap]
    have h1 : ∀ x ∈ A, sumNat D (fun d => sumNat A (fun y => if x - y = d then 1 else 0)) = k := fun x hx => by
      rw [sumNat_swap]
      have h2 : ∀ y ∈ A, sumNat D (fun d => if x - y = d then 1 else 0) = 1 := fun y hy => by
        have hc : sumNat D (fun d => if x - y = d then 1 else 0) =
                  sumNat D (fun d => if d = x - y then 1 else 0) :=
          sumNat_congr D _ _ (fun d _ => by by_cases h : d = x - y <;> simp [h, eq_comm])
        rw [hc]; exact sumNat_ite_unique D hDnd (x - y) (hDcov x hx y hy) (fun _ => 1)
      rw [sumNat_congr A _ _ h2, sumNat_const, Nat.mul_one]
    rw [sumNat_congr A _ _ h1, sumNat_const]
  -- Apply exact weighted AM–GM to `(D, diffCountZ A, diffCountZ A)`:
  have ham := nat_weighted_am_gm_list D (diffCountZ A) (diffCountZ A)
  rw [hsum_w, ← addEnergyZ_eq_sum_diffCount_sq A D hDnd hDcov] at ham
  have hE := exact_max_additive_energy_Z A hs
  -- Part 1: `(3 * k²)^(k²) * N ≤ (3 * E(A))^(k²) ≤ (2 * k³ + k)^(k²)`!
  have hpart1 : (3 * (k * k)) ^ (k * k) * negentPow D (diffCountZ A) ≤ (2 * k ^ 3 + k) ^ (k * k) := by
    unfold negentPow
    have hmul := Nat.mul_le_mul_left (3 ^ (k * k)) ham
    have hL : 3 ^ (k * k) * ((k * k) ^ (k * k) * prodNat D (fun x => diffCountZ A x ^ diffCountZ A x)) =
              (3 * (k * k)) ^ (k * k) * prodNat D (fun x => diffCountZ A x ^ diffCountZ A x) := by
      rw [← Nat.mul_assoc, ← Nat.mul_pow]
    have hR : 3 ^ (k * k) * (addEnergyZ A) ^ (k * k) = (3 * addEnergyZ A) ^ (k * k) := by
      rw [← Nat.mul_pow]
    rw [hL, hR] at hmul
    exact Nat.le_trans hmul (Nat.pow_le_pow_left hE (k * k))
  refine ⟨hpart1, ?_⟩
  -- Part 2: For `k ≥ 2`, `4 * (2k³ + k) ≤ 9 * k³`, cancelling `(3 * k²)^(k²)` gives `4^(k²) * N ≤ (3k)^(k²)`!
  intro hk2
  have hquad : 4 * (2 * k ^ 3 + k) ≤ 9 * (k * k * k) := by
    have hk3 : k ^ 3 = k * k * k := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    have hksq : 4 ≤ k * k := Nat.mul_le_mul hk2 hk2
    have h4k : 4 * k ≤ k * k * k := Nat.mul_le_mul_right k hksq
    rw [hk3]; omega
  have hstep1 := Nat.mul_le_mul_left (4 ^ (k * k)) hpart1
  have hstep2 : 4 ^ (k * k) * (2 * k ^ 3 + k) ^ (k * k) ≤ (9 * (k * k * k)) ^ (k * k) := by
    rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hquad (k * k)
  have hchain := Nat.le_trans hstep1 hstep2
  have hpos : 0 < (3 * (k * k)) ^ (k * k) := Nat.pow_pos (by have : 0 < k * k := Nat.mul_pos (by omega) (by omega); omega)
  have hL : 4 ^ (k * k) * ((3 * (k * k)) ^ (k * k) * negentPow D (diffCountZ A)) =
            (3 * (k * k)) ^ (k * k) * (4 ^ (k * k) * negentPow D (diffCountZ A)) := by grind
  have hR : (9 * (k * k * k)) ^ (k * k) = (3 * (k * k)) ^ (k * k) * (3 * k) ^ (k * k) := by
    rw [← Nat.mul_pow]; congr 1; grind
  rw [hL, hR] at hchain
  exact Nat.le_of_mul_le_mul_left hchain hpos

/-! ### Part 4: Ruzsa Covering Lemma on `ℤ` (Constructive Disjoint-Translate Packing) -/

/-- Decidable check whether `a + B` is disjoint from `t + B`. -/
def translateDisjointZ (B : List Int) (a t : Int) : Bool :=
  B.all (fun b1 => B.all (fun b2 => decide (a + b1 ≠ t + b2)))

/-- Greedy maximal disjoint-translate packing `T ⊆ A` relative to `B`. -/
def greedyPackingZ (B : List Int) : List Int → List Int → List Int
  | [], acc => acc
  | a :: rest, acc =>
    if acc.all (fun t => translateDisjointZ B a t) then
      greedyPackingZ B rest (a :: acc)
    else
      greedyPackingZ B rest acc

theorem translateDisjointZ_iff (B : List Int) (a t : Int) :
    translateDisjointZ B a t = true ↔ ∀ b1 ∈ B, ∀ b2 ∈ B, a + b1 ≠ t + b2 := by
  unfold translateDisjointZ
  simp only [List.all_eq_true, decide_eq_true_eq]

theorem greedyPackingZ_subset (B : List Int) (rem acc : List Int) :
    ∀ x ∈ greedyPackingZ B rem acc, x ∈ rem ∨ x ∈ acc := by
  induction rem generalizing acc with
  | nil => intro x hx; exact Or.inr hx
  | cons a rest ih =>
    intro x hx
    simp only [greedyPackingZ] at hx
    by_cases h : acc.all (fun t => translateDisjointZ B a t) = true
    · simp only [h, ↓reduceIte] at hx
      rcases ih (a :: acc) x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem a h1)
      · rcases List.mem_cons.mp h2 with rfl | hacc
        · exact Or.inl (List.mem_cons_self ..)
        · exact Or.inr hacc
    · simp only [h] at hx
      rcases ih acc x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem a h1)
      · exact Or.inr h2

theorem greedyPackingZ_mono_acc (B : List Int) (rem acc : List Int) :
    ∀ x ∈ acc, x ∈ greedyPackingZ B rem acc := by
  induction rem generalizing acc with
  | nil => intro x hx; exact hx
  | cons a rest ih =>
    intro x hx
    simp only [greedyPackingZ]
    by_cases h : acc.all (fun t => translateDisjointZ B a t) = true
    · simp only [h, ↓reduceIte]; exact ih (a :: acc) x (List.mem_cons_of_mem a hx)
    · simp only [h]; exact ih acc x hx

theorem greedyPackingZ_disjoint (B : List Int) (hBne : B ≠ []) (rem acc : List Int)
    (hacc_nd : acc.Nodup)
    (hacc_disj : ∀ t1 ∈ acc, ∀ t2 ∈ acc, t1 ≠ t2 → ∀ b1 ∈ B, ∀ b2 ∈ B, t1 + b1 ≠ t2 + b2) :
    (greedyPackingZ B rem acc).Nodup ∧
    (∀ t1 ∈ greedyPackingZ B rem acc, ∀ t2 ∈ greedyPackingZ B rem acc, t1 ≠ t2 →
      ∀ b1 ∈ B, ∀ b2 ∈ B, t1 + b1 ≠ t2 + b2) := by
  induction rem generalizing acc with
  | nil => exact ⟨hacc_nd, hacc_disj⟩
  | cons a rest ih =>
    simp only [greedyPackingZ]
    by_cases h : acc.all (fun t => translateDisjointZ B a t) = true
    · simp only [h, ↓reduceIte]
      have hall : ∀ t ∈ acc, ∀ b1 ∈ B, ∀ b2 ∈ B, a + b1 ≠ t + b2 := fun t ht =>
        (translateDisjointZ_iff B a t).mp (List.all_eq_true.mp h t ht)
      have ha_not_acc : a ∉ acc := by
        intro hmem
        cases B with
        | nil => exact hBne rfl
        | cons b0 _ => exact hall a hmem b0 (List.mem_cons_self ..) b0 (List.mem_cons_self ..) rfl
      refine ih (a :: acc) (List.nodup_cons.mpr ⟨ha_not_acc, hacc_nd⟩) (fun t1 ht1 t2 ht2 hne b1 hb1 b2 hb2 => ?_)
      rcases List.mem_cons.mp ht1 with rfl | ht1' <;> rcases List.mem_cons.mp ht2 with rfl | ht2'
      · exact absurd rfl hne
      · exact hall t2 ht2' b1 hb1 b2 hb2
      · exact fun heq => hall t1 ht1' b2 hb2 b1 hb1 heq.symm
      · exact hacc_disj t1 ht1' t2 ht2' hne b1 hb1 b2 hb2
    · simp only [h]; exact ih acc hacc_nd hacc_disj

theorem list_exists_false_of_not_all {α : Type} (L : List α) (p : α → Bool)
    (h : L.all p ≠ true) : ∃ x ∈ L, p x = false := by
  induction L with
  | nil => simp at h
  | cons a t ih =>
    cases ha : p a
    · exact ⟨a, List.mem_cons_self .., ha⟩
    · have ht : t.all p ≠ true := fun h' => h (by simp [ha, h'])
      obtain ⟨x, hx, hpx⟩ := ih ht
      exact ⟨x, List.mem_cons_of_mem a hx, hpx⟩

theorem greedyPackingZ_covers (B : List Int) (hBne : B ≠ []) (rem acc : List Int) :
    ∀ a ∈ rem, ∃ t ∈ greedyPackingZ B rem acc, ∃ b1 ∈ B, ∃ b2 ∈ B, a = t + b2 - b1 := by
  induction rem generalizing acc with
  | nil => intro a ha; cases ha
  | cons x rest ih =>
    intro a ha
    simp only [greedyPackingZ]
    by_cases h : acc.all (fun t => translateDisjointZ B x t) = true
    · simp only [h, ↓reduceIte]
      rcases List.mem_cons.mp ha with rfl | hrest
      · cases hB : B with
        | nil => exact absurd hB hBne
        | cons b0 bs =>
          refine ⟨a, greedyPackingZ_mono_acc (b0 :: bs) rest (a :: acc) a (List.mem_cons_self ..),
                  b0, List.mem_cons_self .., b0, List.mem_cons_self .., by omega⟩
      · exact ih (x :: acc) a hrest
    · simp only [h]
      rcases List.mem_cons.mp ha with rfl | hrest
      · obtain ⟨t, ht, htf⟩ := list_exists_false_of_not_all acc (fun t => translateDisjointZ B a t) h
        unfold translateDisjointZ at htf
        have hnot1 : B.all (fun b1 => B.all (fun b2 => decide (a + b1 ≠ t + b2))) ≠ true := by
          rw [htf]; decide
        obtain ⟨b1, hb1, hb1f⟩ := list_exists_false_of_not_all B _ hnot1
        have hnot2 : B.all (fun b2 => decide (a + b1 ≠ t + b2)) ≠ true := by
          rw [hb1f]; decide
        obtain ⟨b2, hb2, hb2f⟩ := list_exists_false_of_not_all B _ hnot2
        have heq : a + b1 = t + b2 := by
          by_cases hcmp : a + b1 = t + b2
          · exact hcmp
          · simp [hcmp] at hb2f
        exact ⟨t, greedyPackingZ_mono_acc B rest acc t ht, b1, hb1, b2, hb2, by omega⟩
      · exact ih acc a hrest

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] (L1 L2 : List α)
    (h1 : L1.Nodup) (hsub : ∀ x ∈ L1, x ∈ L2) : L1.length ≤ L2.length := by
  induction L1 generalizing L2 with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    have ⟨ha_not_t, ht_nd⟩ := List.nodup_cons.mp h1
    have ha_in : a ∈ L2 := hsub a (List.mem_cons_self ..)
    have herase_len : (L2.erase a).length + 1 = L2.length := by
      have := List.length_erase_of_mem ha_in
      have hpos : 0 < L2.length := by cases L2 with | nil => cases ha_in | cons _ _ => simp
      omega
    have hsub_t : ∀ x ∈ t, x ∈ L2.erase a := fun x hx => by
      have hne : x ≠ a := fun heq => ha_not_t (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih (L2.erase a) ht_nd hsub_t
    rw [List.length_cons]
    omega

theorem flatMap_nodup_of_disjoint (T B : List Int) (hT : T.Nodup) (hB : B.Nodup)
    (hdisj : ∀ t1 ∈ T, ∀ t2 ∈ T, t1 ≠ t2 → ∀ b1 ∈ B, ∀ b2 ∈ B, t1 + b1 ≠ t2 + b2) :
    (T.flatMap (fun t => B.map (fun b => t + b))).Nodup := by
  induction T with
  | nil => exact List.nodup_nil
  | cons t0 ts ih =>
    have ⟨ht0, hts⟩ := List.nodup_cons.mp hT
    simp only [List.flatMap_cons]
    rw [List.nodup_append]
    refine ⟨?_, ih hts (fun t1 ht1 t2 ht2 => hdisj t1 (List.mem_cons_of_mem t0 ht1) t2 (List.mem_cons_of_mem t0 ht2)), ?_⟩
    · have hinj : ∀ b1 b2 : Int, t0 + b1 = t0 + b2 → b1 = b2 := fun _ _ h => by omega
      clear ih hdisj ht0 hts
      induction B with
      | nil => exact List.nodup_nil
      | cons b0 bs ihb =>
        have ⟨hb0, hbs⟩ := List.nodup_cons.mp hB
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hmem => ?_, ihb hbs⟩
        rcases List.mem_map.mp hmem with ⟨b', hb', heq⟩
        exact hb0 ((hinj b' b0 heq) ▸ hb')
    · intro x hx y hy hxy
      subst hxy
      rcases List.mem_map.mp hx with ⟨b1, hb1, rfl⟩
      rcases List.mem_flatMap.mp hy with ⟨t2, ht2, hy2⟩
      rcases List.mem_map.mp hy2 with ⟨b2, hb2, heq⟩
      have hne : t0 ≠ t2 := fun h => ht0 (h ▸ ht2)
      exact hdisj t0 (List.mem_cons_self ..) t2 (List.mem_cons_of_mem t0 ht2) hne b1 hb1 b2 hb2 heq.symm

/-- **CONSTRUCTIVE RUZSA COVERING LEMMA ON `ℤ` (`S2-E`, ZERO FLOATS, ZERO AXIOMS):**
    For EVERY finite `Nodup` subsets `A, B ⊂ ℤ` with `B ≠ []` and ANY finite list `S ⊇ A + B`:
    there exists a `Nodup` subset `T ⊆ A` such that:
    1. `T.length * B.length ≤ S.length` (so `|T| ≤ |A + B| / |B|`), AND
    2. `∀ a ∈ A, ∃ t ∈ T, ∃ b1 ∈ B, ∃ b2 ∈ B, a = t + b2 - b1` (`A ⊆ T + B - B`)! -/
theorem ruzsa_covering_lemma_Z (A B S : List Int)
    (hBnd : B.Nodup) (hBne : B ≠ [])
    (hScov : ∀ a ∈ A, ∀ b ∈ B, a + b ∈ S) :
    ∃ T : List Int,
      T.Nodup ∧
      (∀ t ∈ T, t ∈ A) ∧
      T.length * B.length ≤ S.length ∧
      (∀ a ∈ A, ∃ t ∈ T, ∃ b1 ∈ B, ∃ b2 ∈ B, a = t + b2 - b1) := by
  let T := greedyPackingZ B A []
  have hTsub : ∀ t ∈ T, t ∈ A := fun t ht => by
    rcases greedyPackingZ_subset B A [] t ht with h1 | h2
    · exact h1
    · cases h2
  have ⟨hTnd, hTdisj⟩ := greedyPackingZ_disjoint B hBne A [] List.nodup_nil (fun _ h => by cases h)
  have hTcov := greedyPackingZ_covers B hBne A []
  let TB := T.flatMap (fun t => B.map (fun b => t + b))
  have hTB_nd : TB.Nodup := flatMap_nodup_of_disjoint T B hTnd hBnd hTdisj
  have hTB_sub : ∀ x ∈ TB, x ∈ S := by
    intro x hx
    rcases List.mem_flatMap.mp hx with ⟨t, ht, hxb⟩
    rcases List.mem_map.mp hxb with ⟨b, hb, rfl⟩
    exact hScov t (hTsub t ht) b hb
  have hTB_len : TB.length = T.length * B.length := by
    dsimp only [TB]
    clear hTB_nd hTB_sub hTdisj hTsub hTcov hTnd
    induction T with
    | nil => simp
    | cons t ts ih =>
      rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  have hcard := nodup_length_le_of_subset TB S hTB_nd hTB_sub
  rw [hTB_len] at hcard
  exact ⟨T, hTnd, hTsub, hcard, hTcov⟩

end Wave4Singularities.S2
