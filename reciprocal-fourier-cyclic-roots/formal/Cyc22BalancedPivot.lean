module

public import Cyc22BalancedSupport
public import Cyc22BalancedLeading

/-!
# A nonzero sixth row moment without a supporting determinant premise
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

private theorem remove_weight (T : Finset F) (y : F) (A : F → F) (j : ℕ) :
    rowSum (T.erase y) (fun t => (t-y)*A t) j =
      rowSum T A (j+1) - y*rowSum T A j := by
  unfold rowSum
  have hz (x : F) (hx : x ∈ T) (hne : x ∉ T.erase y) :
      x^j * ((x-y)*A x) = 0 := by
    have e : x = y := Classical.byContradiction fun h => hne (Finset.mem_erase.mpr ⟨h,hx⟩)
    rw [e,sub_self,zero_mul,mul_zero]
  rw [Finset.sum_subset (Finset.erase_subset y T) hz]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [pow_succ]
  ring

/-- Erase any other point y, multiplying the weights by x−y. The chosen
site survives with a nonzero multiplier and the number of tests drops by one. -/
theorem separate (n : ℕ) :
    ∀ {T : Finset F}, T.card = n → ∀ A : F → F,
      (∀ j < n, rowSum T A j = 0) → ∀ x ∈ T, A x = 0 := by
  induction n with
  | zero =>
    intro T ht A _ x hx
    have := Finset.card_pos.mpr (show T.Nonempty from ⟨x,hx⟩)
    omega
  | succ n ih =>
    intro T ht A hz x hx
    by_cases hn : (T.erase x).Nonempty
    · obtain ⟨y,hy⟩ := hn
      obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hy
      have he : (T.erase y).card = n := by rw [Finset.card_erase_of_mem hmem,ht,Nat.add_sub_cancel]
      have low (j : ℕ) (hj : j < n) :
          rowSum (T.erase y) (fun t => (t-y)*A t) j = 0 := by
        rw [remove_weight T y, hz _ (by omega), hz _ (by omega), mul_zero,sub_zero]
      have h := ih he _ low x (Finset.mem_erase.mpr ⟨Ne.symm hne,hx⟩)
      exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (Ne.symm hne))
    · have emp : T.erase x = ∅ := by
        exact Finset.eq_empty_iff_forall_notMem.mpr fun i hi => hn ⟨i,hi⟩
      have he := hz 0 (by omega)
      rw [rowSum, ← Finset.sum_erase_add _ _ hx,emp,Finset.sum_empty, zero_add,
        pow_zero,one_mul] at he
      exact he

theorem pivot {P : Panel} {h : Tab} (s : Lift P.cut h) : mom h 1 6 0 ≠ 0 := by
  intro he
  have low (j : ℕ) (hj : j < 7) : rowSum P.cut.S (amp h 0) j = 0 := by
    rw [← s.unsigned]
    by_cases e : j = 6
    · rwa [e]
    exact zero_low s (by omega)
  obtain ⟨x,hx⟩ := s.mass
  apply hx
  rw [← amp_zero]
  by_cases hm : x ∈ P.cut.S
  · exact separate 7 P.row_card _ low x hm
  · exact s.outside _ hm

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end
