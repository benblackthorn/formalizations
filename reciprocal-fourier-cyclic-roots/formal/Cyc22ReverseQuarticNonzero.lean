module

public import Cyc22ReverseQuarticSplit
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Recover the nonzero third moment from the punctured product, not a minor premise. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
namespace Quartic

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {R S C D : Keys} {p : F}

theorem actual_product (c : Chart R S C D)
    (h : Forcing (R ∪ S)ᶜ (S.erase 0) D p) {x : F} (hx : x ∈ S.erase 0) :
    moment (R ∪ S)ᶜ (S.erase 0) 3 * rootProduct (R.erase 0) x = punctured x := by
  obtain ⟨hne,hs⟩ := Finset.mem_erase.mp hx
  obtain ⟨h₁,h₂,hu⟩ := row_split c
  have h0 : 0 ∈ S.erase x := Finset.mem_erase.mpr ⟨hne.symm,c.both.2⟩
  have hv : (S.erase x).erase 0 = (S.erase 0).erase x := Finset.erase_right_comm
  have hd := h₂.mono_right (Finset.erase_subset x S)
  rw [pick_third h c.short_only hx, punctured, puncture_split h₂ hu hs]
  unfold rootProduct
  rw [Finset.prod_union hd, Finset.prod_union h₁,
    ← Finset.mul_prod_erase (S.erase x) (fun z => x-z) h0, hv, sub_zero]
  ring

theorem third_nonzero (c : Chart R S C D) (h : Forcing (R ∪ S)ᶜ (S.erase 0) D p) :
    moment (R ∪ S)ᶜ (S.erase 0) 3 ≠ 0 := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (S.erase 0).card by rw [c.short_only]; decide)
  intro hz
  have e := actual_product c h hx
  rw [hz, zero_mul] at e
  exact punctured_ne x e.symm

theorem level (c : Chart R S C D) (h : Forcing (R ∪ S)ᶜ (S.erase 0) D p)
    {x y : F} (hx : x ∈ S.erase 0) (hy : y ∈ S.erase 0) :
    rootProduct (R.erase 0) x = rootProduct (R.erase 0) y := by
  apply mul_left_cancel₀ (third_nonzero c h)
  rw [actual_product c h hx,actual_product c h hy,punctured_same x y]

end Quartic
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
end
