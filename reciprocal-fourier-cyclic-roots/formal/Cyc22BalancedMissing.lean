module

public import Cyc22BalancedScale

/-!
# The missing fifth coefficient from the actual centered six-site sum
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

private theorem remove_root (a : ℕ → F) (n : ℕ) (x y : F)
    (hne : x ≠ y) (hx : nest a (n+1) x = 0) (hy : nest a (n+1) y = 0) :
    nest (fun j => nest a (j+1) y) n x = 0 := by
  let b := fun j => nest a (j+1) y
  have he (m : ℕ) : nest a (m+1) x - nest a (m+1) y = (x-y)*nest b m x := by
    induction m with
    | zero => simp [nest]
    | succ m ih =>
      change (a (m+1) + x*nest a (m+1) x) - (a (m+1) + y*nest a (m+1) y) =
        (x-y)*(nest a (m+1) y + x*nest b m x)
      rw [sub_eq_iff_eq_add.mp ih]
      ring
  have e := he n
  rw [hx,hy,sub_self] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (sub_ne_zero.mpr hne)

/-- Vieta for just the coefficient after the leading term. -/
theorem second (n : ℕ) {T : Finset F} (ht : T.card = n+1) (a : ℕ → F)
    (h : ∀ x ∈ T, nest a (n+2) x = 0) : a 1 + a 0 * (∑ x ∈ T, x) = 0 := by
  induction n generalizing T a with
  | zero =>
    obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp ht
    simpa [nest,mul_comm] using h x (Finset.mem_singleton_self _)
  | succ n ih =>
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
    let b := fun j => nest a (j+1) y
    have hb : ∀ x ∈ T.erase y, nest b (n+2) x = 0 := by
      intro x hx
      obtain ⟨hne,hx⟩ := Finset.mem_erase.mp hx
      exact remove_root a _ _ _ hne (h x hx) (h y hy)
    have card : (T.erase y).card = n+1 := by
      rw [Finset.card_erase_of_mem hy,ht,Nat.add_sub_cancel]
    have e := ih card b hb
    change a 1 + y*(a 0+y*0) + (a 0+y*0) * (∑ x ∈ T.erase y, x) = 0 at e
    rw [← Finset.sum_erase_add _ _ hy]
    calc
      _ = a 1 + y*(a 0+y*0) + (a 0+y*0) * (∑ x ∈ T.erase y, x) := by ring
      _ = _ := e

theorem fifth_missing {P : Panel} {h : Tab} (s : Lift P.cut h) : H h 5 1 = 0 := by
  let a := fun j => Uc h 6 (6-j)
  have hz (x : F) (hx : x ∈ P.C) : nest a 7 x = 0 := by
    rw [nest_sum a 6,← Ulow s (by decide : 6 < 10) x hx]
    apply Finset.sum_congr rfl
    intro j hj
    have eq : 6-(6-j) = j := by have := Finset.mem_range.mp hj; omega
    unfold a
    rw [eq]
  have he := second 5 P.nc a hz
  rw [P.center,mul_zero,add_zero] at he
  change fi 5 * H h 5 1 = 0 at he
  exact (mul_eq_zero.mp he).resolve_left (fi_ne (by decide))

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end
