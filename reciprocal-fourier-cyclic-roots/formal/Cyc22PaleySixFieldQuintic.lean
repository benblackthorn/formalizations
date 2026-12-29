module

public import Cyc22PaleySixFieldNewton
public import Cyc22PaleySixFieldCentre

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField.Five

/-- Standard five-site set at zero and opposite offsets one and three. -/
@[expose] def normC : Keys := {0,1,-1,3,-3}

/-- Odd monic quintic with cubic coefficient one and linear coefficient nine. -/
@[expose] def fifth (x : F) : F := x^5+x^3+9*x

theorem fifth_hit : ∀ x y : F, x ≠ y → fifth x = fifth y → x ∈ normC := by
  decide

theorem joint_poly (r : Five) {q : C22ProjectiveRoot} {h : F} (hh : h ≠ 0)
    (hp : r.hit q h 1) (hm : r.hit q h (-1)) :
    ∀ x ∈ r.keys, fifth x = r.sym5 id := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := r.centred hh hp hm
  have he : r.sym2 id = 1 := by
    apply mul_left_cancel₀ (show (2 : F) ≠ 0 by decide)
    rw [n2,n1,h₁,h₂]
    ring
  have hv := r.zero_three h₁ h₃
  have hw : r.sym4 id = 9 := by
    apply mul_left_cancel₀ (show (4 : F) ≠ 0 by decide)
    rw [n4,n1,h₁,h₂,h₃,h₄,he,hv]
    decide
  intro x hx
  rw [← field_zero,via,n1,h₁,he,hv,hw] at hx
  unfold fifth
  simpa only [zero_mul,sub_zero,one_mul,sub_eq_zero] using hx

theorem template (r : Five) {q : C22ProjectiveRoot} {h : F} (hh : h ≠ 0)
    (hp : r.hit q h 1) (hm : r.hit q h (-1)) (hc : r.keys.card = 5) :
    r.keys = normC := by
  have he := r.joint_poly hh hp hm
  apply Finset.eq_of_subset_of_card_le _ (by rw [hc]; decide)
  intro x hx
  obtain ⟨y,hy⟩ := Finset.card_pos.mp
    (show 0 < (r.keys.erase x).card by rw [Finset.card_erase_of_mem hx,hc]; decide)
  obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hy
  exact fifth_hit _ _ hne.symm ((he _ hx).trans (he _ hmem).symm)

end SixField.Five

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
