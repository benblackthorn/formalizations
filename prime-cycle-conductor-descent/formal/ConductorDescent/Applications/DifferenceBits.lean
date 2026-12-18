module

public import ConductorDescent.Applications.DifferenceTests
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Card

/-!
# The counting and interval tests on the bit sets

Only the implication from the actual size bound to the result of
the pruning test is needed. Erasing a bit strictly lowers a nonzero
mask, so at least one element disappears on each step.
-/

public section

namespace ConductorDescent.DifferenceTests

private theorem missing_bit (M : ℕ) (hm : M ≠ 0) :
    ∃ i, M.testBit i = true ∧ (M &&& (M - 1)).testBit i = false := by
  by_contra! hh
  have he : M &&& (M - 1) = M := by
    apply Nat.eq_of_testBit_eq
    intro i
    cases hi : M.testBit i with
    | true => exact Bool.eq_true_of_not_eq_false (hh i hi)
    | false => simp [hi]
  exact (show M &&& (M - 1) < M from Nat.and_le_right.trans_lt (by omega)).ne he

theorem atMost_of_card {M k : ℕ} {S : Finset ℕ}
    (hs : ∀ i, M.testBit i = true → i ∈ S) (hc : S.card ≤ k) : atMost k M = true := by
  induction k generalizing M S with
  | zero =>
    have he : M = 0 := by
      by_contra hn
      obtain ⟨i, hi, _⟩ := missing_bit M hn
      have := Finset.card_pos.mpr ⟨i, hs i hi⟩
      omega
    simp [atMost, he]
  | succ k ih =>
    rw [atMost]
    by_cases he : M = 0
    · subst M
      exact ih (S := ∅) (by simp) (by simp)
    obtain ⟨j, hj, hn⟩ := missing_bit M he
    refine ih (S := S.erase j) (fun i hi => Finset.mem_erase.mpr ⟨?_, ?_⟩) ?_
    · exact fun h => by subst i; rw [hn] at hi; contradiction
    · rw [Nat.testBit_and, Bool.and_eq_true] at hi
      exact hs i hi.1
    · rw [Finset.card_erase_of_mem (hs j hj)]
      omega

theorem below_at {p : ℕ → Bool} {n i : ℕ} (h : below p n = true) (hi : i < n) :
    p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [below, Bool.and_eq_true] at h
    by_cases ht : i = n
    · exact ht ▸ h.1
    exact ih h.2 (by omega)

/-- A dilation followed by a translation puts the support into
the ordinary integer interval from zero through fourteen. -/
@[expose]
def InArc (D : Finset (ZMod 29)) : Prop :=
  ∃ a b : ZMod 29, a ≠ 0 ∧ ∀ x ∈ D, (a * x + b).val ≤ 14

private theorem arc_of_mask {D : Finset (ZMod 29)} {M R : ℕ}
    (hs : ∀ x ∈ D, M.testBit x.val = true) (he : M &&& R = M)
    (a b : ZMod 29) (ha : a ≠ 0)
    (hr : ∀ x : Fin 29, R.testBit x.val = true → (a * (show ZMod 29 from x) + b).val ≤ 14) :
    InArc D := by
  refine ⟨a, b, ha, fun x hx => hr x ?_⟩
  have hh := congrArg (fun y : ℕ => y.testBit x.val) he
  rw [Nat.testBit_and, hs x hx, Bool.true_and] at hh
  exact hh

/-- The five masks are the preimages of the interval under the
five indicated affine maps. -/
theorem span_of_within {D : Finset (ZMod 29)} {M : ℕ}
    (hs : ∀ x ∈ D, M.testBit x.val = true) (h : within M = true) : InArc D := by
  simp only [within, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((h | h) | h) | h) | h
  · exact arc_of_mask hs h 1 7 (by decide) (by decide)
  · exact arc_of_mask hs h 2 7 (by decide) (by decide)
  · exact arc_of_mask hs h 1 6 (by decide) (by decide)
  · exact arc_of_mask hs h 1 8 (by decide) (by decide)
  · exact arc_of_mask hs h 3 7 (by decide) (by decide)

end ConductorDescent.DifferenceTests
