module

public import Cyc22BalancedPivot

/-!
# Separate the two row triples before inferring a cubic model
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {P : Panel} {h : Tab}

/-- Positive row powers kill the common site, not the two parity layers. -/
theorem decompose (P : Panel) (A : F → F) {j : ℕ} (hj : j ≠ 0) :
    rowSum P.cut.S A j = rowSum P.X A j + rowSum P.Y A j := by
  have hn : (0:F) ∉ P.X ∪ P.Y := by
    simp only [Finset.mem_union,not_or]
    exact ⟨P.ex,P.ey⟩
  unfold rowSum
  change (∑ x ∈ insert 0 (P.X ∪ P.Y), x^j * A x) = _
  rw [Finset.sum_insert hn, zero_pow hj, zero_mul, zero_add,
    Finset.sum_union P.sep]

theorem total_split (s : Lift P.cut h) {j : ℕ} (hj : j ≠ 0) :
    mom h 1 j 0 = rowSum P.X (amp h 0) j + rowSum P.Y (amp h 0) j := by
  rw [s.unsigned,decompose P _ hj]

theorem signed_split (s : Lift P.cut h) {j : ℕ} (hj : j ≠ 0) :
    mom h P.cut.sign j 0 = rowSum P.X (amp h 0) j - rowSum P.Y (amp h 0) j := by
  rw [s.restrict,decompose P _ hj,sub_eq_add_neg]
  refine congrArg₂ (fun a b : F => a + b) ?_ ?_
  · unfold rowSum
    apply Finset.sum_congr rfl
    intro x hx
    simp [Panel.cut,hx]
  · unfold rowSum
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    have he : x ∉ P.X := fun he => Finset.disjoint_left.mp P.sep he hx
    simp [Panel.cut,hx,he]

theorem low_pair (s : Lift P.cut h) {j : ℕ} (hj : j = 1 ∨ j = 2) :
    rowSum P.X (amp h 0) j = 0 ∧ rowSum P.Y (amp h 0) j = 0 := by
  have hp := total_split s (show j ≠ 0 by rcases hj with rfl | rfl <;> decide)
  have hm := signed_split s (show j ≠ 0 by rcases hj with rfl | rfl <;> decide)
  rw [zero_low s (by rcases hj with rfl | rfl <;> decide)] at hp
  rw [signed_low s hj] at hm
  have e := sub_eq_zero.mp hm.symm
  rw [e,← two_mul] at hp
  have z := (mul_eq_zero.mp hp.symm).resolve_left (by decide)
  exact ⟨e.trans z,z⟩

private theorem kill_six (T : Finset F) (ht : T.card = 3) (A : F → F)
    (h₁ : rowSum T A 1 = 0) (h₂ : rowSum T A 2 = 0) (h₃ : rowSum T A 3 = 0) :
    rowSum T A 6 = 0 := by
  have low (j : ℕ) (hj : j < 3) : rowSum T (fun x => x*A x) j = 0 := by
    have he : rowSum T (fun x => x*A x) j = rowSum T A (j+1) := by
      unfold rowSum
      apply Finset.sum_congr rfl
      intro x _
      rw [pow_succ,mul_assoc]
    rw [he]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · exact h₁
    · exact h₂
    · exact h₃
  have hz := separate 3 ht _ low
  unfold rowSum
  apply Finset.sum_eq_zero
  intro x hx
  change x^(5+1) * A x = 0
  rw [pow_succ,mul_assoc,hz x hx,mul_zero]

theorem third_pair (s : Lift P.cut h) :
    rowSum P.Y (amp h 0) 3 = -rowSum P.X (amp h 0) 3 ∧ rowSum P.X (amp h 0) 3 ≠ 0 := by
  have e := (total_split s (by decide : (3:ℕ) ≠ 0)).symm.trans (zero_low s (by decide))
  have he : rowSum P.Y (amp h 0) 3 = -rowSum P.X (amp h 0) 3 :=
    add_left_cancel (e.trans (add_neg_cancel (rowSum P.X (amp h 0) 3)).symm)
  refine ⟨he,?_⟩
  intro h₃
  have a := low_pair s (.inl rfl)
  have b := low_pair s (.inr rfl)
  apply pivot s
  rw [total_split s (by decide),kill_six _ P.nx _ a.1 b.1 h₃,
    kill_six _ P.ny _ a.2 b.2 (by rw [he,h₃,neg_zero]),zero_add]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end
