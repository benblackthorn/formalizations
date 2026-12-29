module

public import Order25LabelsGuard
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

/- The Gram sum for (k,1) and (k,0) forces πₖ to be surjective, hence bijective. On the values
of the fifth character χ the map c acts by conjugation. -/
namespace LegendrePairs.QuinticTranslation.LabelGuard.Gram

variable {K : Type*} [CommRing K]

/-- The two inverse-pair sums have sum and product −1. -/
private theorem pair_sums [IsDomain K] (χ : Five → K) (h0 : χ 0 = 1) (h1 : χ 1 ≠ 1)
    (ha : ∀ a b, χ (a+b) = χ a * χ b) :
    let X := χ 1 + χ (-1)
    let Y := χ 2 + χ (-2)
    X+Y = -1 ∧ X*Y = -1 := by
  let X := χ 1 + χ (-1)
  let Y := χ 2 + χ (-2)
  have e : (χ 1 - 1) * (1 + X + Y) = 0 := by
    rw [sub_mul, one_mul]
    simp only [X, Y, mul_add, mul_one, ← ha, h0,
      show (1 : Five) + 1 = 2 by decide, show (1 : Five) + -1 = 0 by decide,
      show (1 : Five) + 2 = -2 by decide, show (1 : Five) + -2 = -1 by decide]
    ring
  have h := (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr h1)
  have hs : X+Y = -1 := by
    calc
      _ = (1 + X + Y) - 1 := by ring
      _ = _ := by rw [h, zero_sub]
  refine ⟨hs, ?_⟩
  calc
    X*Y = X+Y := by
      simp only [X, Y, add_mul, mul_add, ← ha,
        show (1 : Five) + 2 = -2 by decide, show (1 : Five) + -2 = -1 by decide,
        show (-1 : Five) + 2 = 1 by decide, show (-1 : Five) + -2 = 2 by decide]
      ring
    _ = _ := hs

private theorem odd_obstruction [CharZero K] (X Y : K) (hs : X+Y = -1) (hp : X*Y = -1)
    (a b : ℕ) (tot : a+b = 25) (zero : (a : K)*X + (b : K)*Y = 0) : False := by
  have e : ((5*a*b : ℕ) : K) = (((a+b)^2 : ℕ) : K) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_pow]
    apply sub_eq_zero.mp
    calc
      _ = ((a : K)-b)^2*(-1) + (a : K)*(b : K)*(-1)^2 := by ring
      _ = ((a : K)-b)^2*(X*Y) + (a : K)*(b : K)*(X+Y)^2 := by rw [hp, hs]
      _ = ((a : K)*X+(b : K)*Y) * ((a : K)*Y+(b : K)*X) := by ring
      _ = 0 := by rw [zero, zero_mul]
  have raw : 5*a*b = (a+b)^2 := Nat.cast_injective e
  have t := congrArg (fun n : ℕ => (n : ZMod 2)) tot
  have v := congrArg (fun n : ℕ => (n : ZMod 2)) raw
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_pow] at t v
  exact (show ∀ x y : ZMod 2, x+y = 25 → 5*x*y ≠ (x+y)^2 by decide) a b t v

variable [IsDomain K] [CharZero K]

/-- No value may be missing from 25 cancelling fifth-root phases. -/
theorem covers (χ : Five → K) (c : K →+* K)
    (h0 : χ 0 = 1) (h1 : χ 1 ≠ 1) (ha : ∀ a b, χ (a+b) = χ a * χ b)
    (hc : ∀ a, c (χ a) = χ (-a)) (p : Site → Five)
    (zero : (∑ i : Site, χ (p i)) = 0) : Function.Surjective p := by
  intro v
  apply Classical.byContradiction
  intro miss
  let d (i : Site) := p i - v
  let X := χ 1 + χ (-1)
  let Y := χ 2 + χ (-2)
  let a (i : Site) : ℕ := if d i = 1 ∨ d i = -1 then 1 else 0
  let b (i : Site) : ℕ := if d i = 1 ∨ d i = -1 then 0 else 1
  have splitTerm (i : Site) :
      (a i : K)*X + (b i : K)*Y = χ (d i) + χ (-d i) := by
    by_cases yes : d i = 1 ∨ d i = -1
    · simp only [a, b, ite_eq_left yes, Nat.cast_one, Nat.cast_zero,
        one_mul, zero_mul, add_zero]
      rcases yes with h | h
      · rw [h]
      · rw [h, neg_neg, add_comm]
    · have ne : d i ≠ 0 := sub_ne_zero.mpr (fun h => miss ⟨i, h⟩)
      have two : ∀ t : Five, t ≠ 0 → ¬(t = 1 ∨ t = -1) → t = 2 ∨ t = -2 := by decide
      simp only [a, b, ite_eq_right yes, Nat.cast_one, Nat.cast_zero,
        one_mul, zero_mul, zero_add]
      rcases two (d i) ne yes with h | h
      · rw [h]
      · rw [h, neg_neg, add_comm]
  have rot : (∑ i : Site, χ (d i)) = 0 := by
    simp only [d, sub_eq_add_neg, ha, ← Finset.sum_mul, zero, zero_mul]
  have rev : (∑ i : Site, χ (-d i)) = 0 := by
    simpa only [map_sum, hc, map_zero] using congrArg c rot
  obtain ⟨hs, hp⟩ := pair_sums χ h0 h1 ha
  refine odd_obstruction X Y hs hp (∑ i, a i) (∑ i, b i) ?_ ?_
  · rw [← Finset.sum_add_distrib]
    have both (i : Site) : a i + b i = 1 := by
      by_cases h : d i = 1 ∨ d i = -1 <;> simp [a, b, h]
    simp [both, Site, Five, ZMod.card]
  · rw [Nat.cast_sum, Nat.cast_sum, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    simp only [splitTerm, Finset.sum_add_distrib, rot, rev, zero_add]

/-- No normalization by 5. The 25 original (s,u) rows are retained. -/
theorem pi_bijective (A : Table) (π D : Five → Five → Five)
    (chart : ∀ s u k x, A (s,u) (k,x) = u*k + π k s*x + D s k)
    (χ : Five → K) (c : K →+* K)
    (h0 : χ 0 = 1) (h1 : χ 1 ≠ 1) (ha : ∀ a b, χ (a+b) = χ a * χ b)
    (hc : ∀ a, c (χ a) = χ (-a)) (k : Five)
    (gram : (∑ i : Site, χ (A i (k,1)) * c (χ (A i (k,0)))) = 0) :
    Function.Bijective (π k) := by
  have eq (i : Site) : χ (A i (k,1)) * c (χ (A i (k,0))) = χ (π k i.1) := by
    obtain ⟨s,u⟩ := i
    rw [hc, ← ha, chart, chart]
    apply congrArg χ
    ring
  simp only [eq] at gram
  have onto : Function.Surjective (π k) := by
    intro v
    obtain ⟨i, hi⟩ := covers χ c h0 h1 ha hc (fun i => π k i.1) gram v
    exact ⟨i.1, hi⟩
  exact ⟨Finite.injective_iff_surjective.mpr onto, onto⟩

end LegendrePairs.QuinticTranslation.LabelGuard.Gram
