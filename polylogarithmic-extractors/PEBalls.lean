module

public import PEExcess
import Mathlib.Analysis.Calculus.Deriv.Pow

public section
noncomputable section

/-! # The Poisson positive part and its first two forward differences -/

section

open Classical

namespace PolylogExtractors

namespace Labels

open Finset

open Tail Poisson

/-- For `z ≥ 0` and `a ≤ j+1`, the expected positive excess of a Poisson count of
    mean `z` over `a`. The same cutoff works at every lower threshold. -/
@[expose] def call (j : ℕ) (a z : ℝ) :=
  z - a + ∑ i ∈ range (j+1), pos (a-i) * pois z i

/-- The forward difference of a positive part replaces a by a−1. -/
@[expose] def delta (j : ℕ) (a z : ℝ) := call j (a-1) z - call j a z

variable {j : ℕ} {a z : ℝ}

theorem at_zero (j : ℕ) (a : ℝ) : call j a 0 = pos (-a) := by
  unfold call
  rw [sum_eq_single_of_mem 0 (by simp)]
  · simp [pois, pos]
    simp only [max_def]
    split_ifs <;> linarith
  intro i _ hi
  simp [pois,zero_pow hi]

theorem at_mean (h : 0 < z) (ρ : ℝ) :
    call ⌊ρ*z⌋₊ (ρ*z) z = z * excess ρ z := by
  unfold call excess
  rw [mul_add, mul_sum]
  congr 1
  · ring
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, pos, pos, mul_max_of_nonneg _ _ h.le,
    mul_sub, mul_div_cancel₀ _ h.ne', mul_zero, mul_comm z ρ]

private theorem shifted (ha : a < j+1) (z : ℝ) :
    (∑ i ∈ range (j+1), pos (a-i) * prev i z) =
    ∑ i ∈ range (j+1), pos (a-1-i) * pois z i := by
  rw [sum_range_succ' (f := fun i => pos (a-i) * prev i z),
    sum_range_succ (f := fun i => pos (a-1-i) * pois z i)]
  simp only [prev, mul_zero, Nat.cast_add, Nat.cast_one, Nat.cast_zero,
    show pos (a-1-j) = 0 from max_eq_right (by linarith), zero_mul, add_zero]
  exact sum_congr rfl fun i _ => by rw [show a - (↑i + 1) = a-1-i by ring]

theorem derivative (ha : a < j+1) (z : ℝ) : HasDerivAt (call j a) (delta j a z) z := by
  have he := HasDerivAt.fun_sum (u := range (j+1)) fun i _ =>
    (mass_deriv i z).const_mul (pos (a-i))
  unfold call delta
  convert ((hasDerivAt_id' z).sub_const a).fun_add he using 1
  simp only [call, mul_sub, sum_sub_distrib, shifted ha]
  ring

theorem diff_deriv (ha : a < j+1) (z : ℝ) :
    HasDerivAt (delta j a) (delta j (a-1) z - delta j a z) z :=
  (derivative (show a-1 < j+1 by linarith) z).fun_sub (derivative ha z)

private theorem kink (x : ℝ) : 0 ≤ pos (x-2) - pos (x-1) - (pos (x-1) - pos x) ∧
    pos (x-2) - pos (x-1) - (pos (x-1) - pos x) ≤ 1 := by
  unfold pos
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

theorem diff_bounds (j : ℕ) (a : ℝ) (hz : 0 ≤ z) :
    0 ≤ delta j (a-1) z - delta j a z ∧ delta j (a-1) z - delta j a z ≤ 1 := by
  let f := fun x => pos (x-2) - pos (x-1) - (pos (x-1) - pos x)
  have h : delta j (a-1) z - delta j a z =
      ∑ i ∈ range (j+1), f (a-i) * pois z i := by
    unfold delta call f
    simp_rw [show ∀ i : ℕ, a - i - 2 = a-1-1-i by intro; ring,
      show ∀ i : ℕ, a - i - 1 = a-1-i by intro; ring, sub_mul, sum_sub_distrib]
    ring
  rw [h]
  exact ⟨sum_nonneg fun i _ => mul_nonneg (kink _).1 (mass_nonneg hz i),
    (sum_le_sum fun i _ => mul_le_of_le_one_left (mass_nonneg hz i) (kink _).2).trans
      (cdf_le hz j)⟩

end Labels
end PolylogExtractors

end

/-! ## The tangent and a one-trial cost -/

section

open Classical

namespace PolylogExtractors

namespace Labels

open Finset

variable {x y z a p : ℝ} {j : ℕ}

private theorem rise {f g : ℝ → ℝ} (he : x ≤ y)
    (hd : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, x ≤ t → t ≤ y → 0 ≤ g t) :
    f x ≤ f y := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc x y)
    (show ContinuousOn f _ from fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    ?_ (Set.left_mem_Icc.mpr he) (Set.right_mem_Icc.mpr he) he
  intro t ht
  rw [(hd t).deriv]
  exact hg t (interior_subset ht).1 (interior_subset ht).2

private theorem slopes (ha : a < j+1) (hx : 0 ≤ x) (h : x ≤ y) :
    delta j a x ≤ delta j a y ∧ delta j a y - delta j a x ≤ y-x := by
  refine ⟨rise h (diff_deriv ha) (fun _ e _ => (diff_bounds j a (hx.trans e)).1),?_⟩
  have hh := rise h (fun t => (hasDerivAt_id' t).fun_sub (diff_deriv ha t))
    (fun _ e _ => sub_nonneg.mpr (diff_bounds j a (hx.trans e)).2)

  linarith

/-- Support at any nonnegative mean. This also accounts for cells of mass zero. -/
theorem support (ha : a < j+1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    call j a x + delta j a x * (y-x) ≤ call j a y := by
  rcases le_total x y with h|h
  · have hh := rise h
      (fun t => (derivative ha t).fun_sub ((hasDerivAt_id' t).const_mul (delta j a x)))
      (fun _ h₁ _ => by simpa only [mul_one] using sub_nonneg.mpr (slopes ha hx h₁).1)

    linarith
  · have hh := rise h
      (fun t => ((hasDerivAt_id' t).const_mul (delta j a x)).fun_sub (derivative ha t))
      (fun _ e h₁ => by
        simpa only [mul_one] using sub_nonneg.mpr (slopes ha (hy.trans e) h₁).1)

    linarith

/-- One Bernoulli step differs from a Poisson increment by at most p²/2
    on the positive part, with no dependence on the current mean or threshold. -/
theorem trial (ha : a < j+1) (hz : 0 ≤ z) (hp : 0 ≤ p) :
    call j a (z+p) ≤ (1-p)*call j a z + p*call j (a-1) z + p^2/2 := by
  have hh := rise (show z ≤ z+p by linarith)
    (fun t => (((hasDerivAt_id' t).const_mul (delta j a z)).fun_add
      ((((hasDerivAt_id' t).sub_const z).pow 2).div_const 2)).fun_sub (derivative ha t))
    (fun t ht _ => by
      have e := (slopes ha hz ht).2
      norm_num
      linarith)
  dsimp [delta] at hh
  linarith

end Labels
end PolylogExtractors

end

/-! ## Independent labels on a finite set -/

section

open Classical

namespace PolylogExtractors

namespace Labels

open Finset

variable {X I : Type} [Fintype X] [Fintype I] [Nonempty I]
  {s : Finset X} {x : X} {i : I}

/-- Number of occurrences of a letter. -/
@[expose] def count (s : Finset X) (i : I) (f : X → I) : ℝ :=
  ∑ x ∈ s, if f x = i then 1 else 0

/-- The probability of a specified letter. -/
@[expose] def chance (I : Type) [Fintype I] : ℝ := 1 / (Fintype.card I : ℝ)

theorem chance_pos (I : Type) [Fintype I] [Nonempty I] : 0 < chance I := by
  unfold chance
  positivity

theorem chance_le (I : Type) [Fintype I] [Nonempty I] : chance I ≤ 1 :=
  one_div_le_one_div_of_le one_pos
    (show (1:ℝ) ≤ Fintype.card I from by exact_mod_cast Fintype.card_pos) |>.trans
      (by norm_num)

theorem chance_mul (I : Type) [Fintype I] [Nonempty I] :
    (Fintype.card I : ℝ) * chance I = 1 := by
  unfold chance
  field_simp

/-- Exchange the letter at one point with an extra uniform letter. -/
private def exchange (x : X) (I : Type) : ((X → I) × I) ≃ ((X → I) × I) where
  toFun z := (Function.update z.1 x z.2, z.1 x)
  invFun z := (Function.update z.1 x z.2, z.1 x)
  left_inv z := by simp
  right_inv z := by simp

theorem fresh (hx : x ∉ s) (i : I) (H : ℝ → ℝ) :
    avg (fun f => H (count (insert x s) i f)) =
    (1 - chance I) * avg (fun f => H (count s i f)) +
      chance I * avg (fun f => H (count s i f + 1)) := by
  let G := fun z : (X → I) × I => H (count (insert x s) i z.1)
  have h (f : X → I) (r : I) :
      G (exchange x I (f,r)) =
        H (count s i f) + (if r = i then H (count s i f + 1) - H (count s i f) else 0) := by
    have h₀ : count s i (Function.update f x r) = count s i f := by
      refine sum_congr rfl fun u hu => ?_
      rw [Function.update_of_ne (show u ≠ x by rintro rfl; contradiction)]
    dsimp [G,exchange,count] at *
    simp only [sum_insert hx, h₀, Function.update_self]
    split <;> simp [add_comm]
  have e := Avg.reindex (exchange x I) G
  rw [Avg.product, Avg.product] at e
  simp only [h, G, Avg.add, Avg.const] at e
  have t (f : X → I) :
      avg (fun r => if r = i then H (count s i f + 1) - H (count s i f) else 0) =
        chance I * (H (count s i f + 1) - H (count s i f)) := by
    rw [avg, chance]
    simp
    ring
  simp_rw [t] at e
  rw [Avg.cmul, Avg.sub] at e
  linarith

end Labels
end PolylogExtractors

end

/-! ## Occupancy estimates, one independent letter at a time -/

section

open Classical

namespace PolylogExtractors

namespace Labels

open Finset

variable {X I : Type} [Fintype X] [Fintype I] [Nonempty I]
  {s : Finset X} {x : X} {i : I}

/-- Binomial variance, including the single-letter alphabet. -/
theorem bin_var (s : Finset X) (i : I) :
    avg (fun f => (count s i f - s.card * chance I)^2) =
      s.card * chance I * (1 - chance I) := by
  induction s using Finset.induction_on with
  | empty => simp [count, Avg.czero]
  | @insert x s hx ih =>
    rw [fresh hx i (fun y => (y - (↑(insert x s).card * chance I))^2)]
    rw [← Avg.cmul, ← Avg.cmul, ← Avg.add]
    have e (f : X → I) :
        (1 - chance I) * (count s i f - (insert x s).card * chance I)^2 +
          chance I * (count s i f + 1 - (insert x s).card * chance I)^2 =
        (count s i f - s.card * chance I)^2 + chance I * (1 - chance I) := by
      rw [card_insert_of_notMem hx]
      push_cast
      ring
    rw [Avg.cong e, Avg.add, Avg.const, ih, card_insert_of_notMem hx]
    push_cast
    ring

theorem fluctuation (s : Finset X) (i : I) :
    avg (fun f => |count s i f - s.card * chance I|) ≤
      Real.sqrt (s.card * chance I) := by
  have hp := chance_pos I
  have h := Avg.square (fun f => |count s i f - s.card * chance I|)
  simp only [sq_abs, bin_var] at h
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity)]
  exact h.trans (mul_le_of_le_one_right (by positivity) (by linarith))

/-- The positive part of the binomial count pays at most half p² per trial. -/
theorem bin_call (s : Finset X) (i : I) {j : ℕ} {a : ℝ} (ha : a < j+1) :
    call j a (s.card * chance I) ≤
      avg (fun f => pos (count s i f - a)) + s.card * chance I^2/2 := by
  induction s using Finset.induction_on generalizing a with
  | empty => simp [count, at_zero, Avg.const]
  | @insert x s hx ih =>
    have hp := chance_pos I
    have first := trial ha (show 0 ≤ (s.card:ℝ) * chance I by positivity) hp.le
    refine le_trans ?_ (le_trans first ?_)
    · rw [card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have h := mul_le_mul_of_nonneg_left (ih ha) (sub_nonneg.mpr (chance_le I))
    have h' := mul_le_mul_of_nonneg_left (ih (a := a-1) (by linarith)) hp.le
    rw [fresh hx i (fun x => pos (x-a)), card_insert_of_notMem hx]
    push_cast
    simp_rw [show ∀ y : ℝ, y+1-a = y-(a-1) by intro; ring]
    linarith

end Labels
end PolylogExtractors

end
