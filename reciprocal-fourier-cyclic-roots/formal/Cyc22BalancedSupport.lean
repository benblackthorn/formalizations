module

public import Cyc22BalancedOrders

/-!
# Restriction of the moments to the specified row support
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Each cyclic order is itself a row signal over the prime field. -/
@[expose] noncomputable def amp (h : Tab) (m : ℕ) (x : F) : F :=
  fi m * ∑ i : F, i^m * (h x i : F)

/-- Power moment of a field function on the designated rows. -/
@[expose] def rowSum (T : Finset F) (A : F → F) (j : ℕ) : F :=
  ∑ x ∈ T, x^j * A x

theorem amp_zero (h : Tab) (x : F) :
    amp h 0 x = ((∑ i, h x i : ℤ) : F) := by
  simp [amp,fi]

theorem Lift.outside {c : Cut} {h : Tab} (s : Lift c h) (m : ℕ)
    {x : F} (hx : x ∉ c.S) : amp h m x = 0 := by
  simp [amp,s.support x hx]

theorem Lift.restrict {c : Cut} {h : Tab} (s : Lift c h) (w : F → ℤ) (j m : ℕ) :
    mom h w j m = rowSum c.S (fun x => (w x : F)*amp h m x) j := by
  unfold rowSum
  have hz (x : F) (_ : x ∈ Finset.univ) (hx : x ∉ c.S) :
      x^j * ((w x : F)*amp h m x) = 0 := by rw [s.outside m hx,mul_zero,mul_zero]
  rw [Finset.sum_subset (Finset.subset_univ c.S) hz]
  rw [mom,atom,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  unfold amp
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem Lift.unsigned {c : Cut} {h : Tab} (s : Lift c h) (j m : ℕ) :
    mom h 1 j m = rowSum c.S (amp h m) j := by
  simpa only [Pi.one_apply,Int.cast_one,one_mul] using s.restrict 1 j m

theorem Panel.row_card (P : Panel) : P.cut.S.card = 7 := by
  change (insert 0 (P.X ∪ P.Y)).card = 7
  have hn : (0:F) ∉ P.X ∪ P.Y := by simp only [Finset.mem_union,not_or]; exact ⟨P.ex,P.ey⟩
  rw [Finset.card_insert_of_notMem hn, Finset.card_union_of_disjoint P.sep, P.nx, P.ny]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end
