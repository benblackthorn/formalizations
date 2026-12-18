module

public import ConductorDescent.Applications.Carry
public import ConductorDescent.Statements.ResidueWords

/-!
# Necessary conditions for lifting the low words

In addition to the modular count equations, the pooled number of borrows
is zero modulo five at each lag. These constraints involve only low digits.
-/

public section

namespace ConductorDescent

variable {G : Type*} [Group G] [Fintype G] {u v : G → ZMod 5}

/-- Tests on the low words from the first two digits of the lag exponents. -/
@[expose]
def LiftTests (u v : G → ZMod 5) : Prop :=
  ModularCounts u v ∧ ∀ t, (∑ x, borrow (u x) (u (x * t))) +
    (∑ x, borrow (v x) (v (x * t))) = 0

/-- Every normalized pair at order twenty-five gives two words passing the tests. -/
theorem lift_tests {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 25)
    {A B : CyclicTime 29 → ℂ} (h : (A, B) ∈ normalizedPairs 25 (CyclicTime 29))
    {u v : ResidueWord} (hu : IsResidueWord ξ A u) (hv : IsResidueWord ξ B v) :
    LiftTests u v := by
  obtain ⟨e, he⟩ := hu
  obtain ⟨f, hf⟩ := hv
  rw [show u = fun x => ((e x).val : ZMod 5) from funext fun x => (he x).2,
    show v = fun x => ((f x).val : ZMod 5) from funext fun x => (hf x).2]
  exact ⟨modular_counts (n := 0) hξ h e f (fun x => (he x).1) (fun x => (hf x).1),
    pooled_borrow (n := 0) hξ h e f (fun x => (he x).1) (fun x => (hf x).1)⟩

/-- Ordered transitions, counted with an arbitrary weight in the field of five elements. -/
@[expose]
def transitions (u : G → ZMod 5) (t : G) (F : ZMod 5 → ZMod 5 → ZMod 5) : ZMod 5 :=
  ∑ x, F (u x) (u (x * t))

/-- Indicator of one directed bin. -/
@[expose]
def bin (d a b : ZMod 5) : ZMod 5 := if a - b = d then 1 else 0

/-- Each nonzero bin has zero pooled count modulo five, including at the identity. -/
theorem ModularCounts.bin_zero (h : ModularCounts u v) {d : ZMod 5} (hd : d ≠ 0) (t : G) :
    transitions u t (bin d) + transitions v t (bin d) = 0 := by
  by_cases ht : t = 1
  · subst t
    simp [transitions, bin, Ne.symm hd]
  have hm := h.2.2 t ht d
  rw [ite_eq_right (Ne.symm hd), zero_add] at hm
  exact hm

private theorem weighted_bins (u : G → ZMod 5) (t : G) (H : ZMod 5 → ZMod 5) :
    transitions u t (fun a b => H (a - b)) =
      ∑ d : ZMod 5, H d * transitions u t (bin d) := by
  unfold transitions bin
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := ZMod 5))]
  simp [mul_ite]

/-- Every weight on differences vanishing at zero has zero pooled sum. -/
theorem ModularCounts.weighted (h : ModularCounts u v) (H : ZMod 5 → ZMod 5) (hH : H 0 = 0)
    (t : G) :
    transitions u t (fun a b => H (a - b)) + transitions v t (fun a b => H (a - b)) = 0 := by
  rw [weighted_bins, weighted_bins, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro d _
  by_cases hd : d = 0
  · rw [hd, hH, zero_mul, zero_mul, add_zero]
  · rw [← mul_add, h.bin_zero hd, mul_zero]

/-- The sum of endpoint differences cancels on a complete lag. -/
theorem transitions_telescope (u : G → ZMod 5) (t : G) (F : ZMod 5 → ZMod 5 → ZMod 5)
    (H K : ZMod 5 → ZMod 5) (c : ZMod 5)
    (he : ∀ x y, F (u x) (u y) =
      H (u x - u y) + c * borrow (u x) (u y) - K (u x) + K (u y)) :
    transitions u t F = transitions u t (fun a b => H (a - b)) +
      c * transitions u t borrow := by
  have ht := Equiv.sum_comp (Equiv.mulRight t) (fun x => K (u x))
  simp only [Equiv.coe_mulRight] at ht
  unfold transitions
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ht, sub_add_cancel,
    Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Only the lag portion of the tests is invariant under independent
translations of the digit labels. Keep every weight on differences
vanishing at zero and also the borrows. -/
@[expose]
def LagTests (u v : G → ZMod 5) : Prop :=
  (∀ H : ZMod 5 → ZMod 5, H 0 = 0 → ∀ t,
    transitions u t (fun a b => H (a - b)) +
      transitions v t (fun a b => H (a - b)) = 0) ∧
  ∀ t, transitions u t borrow + transitions v t borrow = 0

/-- Forget the row equations while keeping the pooled lag tests. -/
theorem LiftTests.lags (h : LiftTests u v) : LagTests u v :=
  ⟨h.1.weighted, h.2⟩

/-- A transition weight built from bins, borrows and a telescoping difference
has pooled sum zero. The formula need only hold on the occupied letters. -/
theorem LagTests.transfer (h : LagTests u v) (t : G)
    (F : ZMod 5 → ZMod 5 → ZMod 5) (H K : ZMod 5 → ZMod 5) (c : ZMod 5) (hH : H 0 = 0)
    (he : ∀ x y, F (u x) (u y) =
      H (u x - u y) + c * borrow (u x) (u y) - K (u x) + K (u y))
    (hf : ∀ x y, F (v x) (v y) =
      H (v x - v y) + c * borrow (v x) (v y) - K (v x) + K (v y)) :
    transitions u t F + transitions v t F = 0 := by
  have hb : transitions u t borrow + transitions v t borrow = 0 := h.2 t
  rw [transitions_telescope u t F H K c he, transitions_telescope v t F H K c hf, add_add_add_comm,
    h.1 H hH, ← mul_add, hb, mul_zero, add_zero]

end ConductorDescent
