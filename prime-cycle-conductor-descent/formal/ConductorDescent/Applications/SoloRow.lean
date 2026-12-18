module

public import ConductorDescent.Applications.RefinementValues

/-!
# Displacements when the opposite row is binary

For a code with only one value on each parity class, the
signed odd displacement is a telescoping difference. There
are no displacements equal to two.
-/

public section

namespace ConductorDescent.Solo

open Motion Refinement

/-- Detect the opposite code. -/
@[expose]
def opposite (d : ℤ) : ZMod 5 := if d = 2 then 1 else 0

/-- The two displacement sums for one row. -/
structure Separate (U : Heights) : Prop where
  odd : ∀ t, ∑ i, Refinement.turn (difference U t i % 4) = 0
  even : ∀ t, ∑ i, opposite (difference U t i % 4) = 0

variable {U V : Heights}

private theorem turn_neg (x : ℤ) : Refinement.turn (-x % 4) = -Refinement.turn (x % 4) := by
  have h : x % 4 = 0 ∧ -x % 4 = 0 ∨ x % 4 = 1 ∧ -x % 4 = 3 ∨
      x % 4 = 2 ∧ -x % 4 = 2 ∨ x % 4 = 3 ∧ -x % 4 = 1 := by omega
  rcases h with ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩ <;> rw [h, k] <;> decide

private theorem two_values (hv : FourCodes V) (h : Unsplit 4 V) (i j : CyclicTime 29) :
    V i = V j ∨ V i = V 1 ∨ V j = V 1 := by
  have a := h i j
  have b := h i 1
  have c := h j 1
  have hi := hv i
  have hj := hv j
  have hk := hv 1
  omega

private theorem only_two (hv : FourCodes V) (h : Unsplit 4 V) : Separate V := by
  constructor
  · intro t
    let w (i : CyclicTime 29) := Refinement.turn ((V i - V 1) % 4)
    have hh (i j) : Refinement.turn ((V i - V j) % 4) = w i - w j := by
      unfold w
      have h₀ : Refinement.turn (0 % 4) = 0 := by decide
      rcases two_values hv h i j with he | he | he
      · rw [he, sub_self, h₀, sub_self]
      · rw [he, sub_self, h₀, zero_sub, ← turn_neg, neg_sub]
      rw [he, sub_self, h₀, sub_zero]
    simp only [difference, hh, Finset.sum_sub_distrib]
    have he := Equiv.sum_comp (Equiv.mulRight t) w
    simp only [Equiv.coe_mulRight] at he
    rw [he, sub_self]
  intro t
  refine Finset.sum_eq_zero fun i _ => ?_
  have hh := h i (i * t)
  rw [opposite, difference, ite_eq_right (by omega)]

private theorem single (h : Counts 4 U V) (g : ℤ → ZMod 5) (hg : g 0 = 0)
    (t : CyclicTime 29) (hv : ∑ i, g (difference V t i % 4) = 0) :
    ∑ i, g (difference U t i % 4) = 0 := by
  have hd := h.lags (fun x => (g x).val) (by rw [hg, ZMod.val_zero]) t
  simpa only [Nat.cast_add, Nat.cast_sum, ZMod.natCast_zmod_val, hv, add_zero] using
    (ZMod.natCast_eq_zero_iff _ 5).mpr hd

theorem separate (hv : FourCodes V) (hs : Unsplit 4 V) (h : Counts 4 U V) : Separate U := by
  have hh := only_two hv hs
  exact ⟨fun t => single h Refinement.turn (by decide) t (hh.odd t),
    fun t => single h opposite (by decide) t (hh.even t)⟩

end ConductorDescent.Solo
