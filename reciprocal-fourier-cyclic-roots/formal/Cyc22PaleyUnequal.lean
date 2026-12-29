module

public import Cyc22PaleySignedProbe
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Erase

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {X C D : Keys} {y : F} {A B : Signal}

theorem one_absent {C D : Keys} (he : (C ∪ D).card = 10) :
    ∃ h : F, C ∪ D = Finset.univ.erase h := by
  have hc : ((C ∪ D)ᶜ).card = 1 := by rw [key_compl,he]
  obtain ⟨h,e⟩ := Finset.card_eq_one.mp hc
  refine ⟨h,?_⟩
  apply Finset.ext
  intro i
  have hi : i ∉ C ∪ D ↔ i = h := by
    rw [← Finset.mem_compl,e,Finset.mem_singleton]
  rw [Finset.mem_erase]
  simp only [Finset.mem_univ,and_true,ne_eq,← hi,not_not]

/-- One actual minority key against the unbalanced 6+4 columns
cannot furnish a row relation. The equal case is handled elsewhere. -/
theorem unequal_eight_impossible (hx : X.card = 7) (hc : C.card = 6)
    (hd : D.card = 4) (ha : Disjoint C D) (v : ChannelsAt q X {y} C D A B) : False := by
  have he : (C ∪ D).card = 10 := by rw [Finset.card_union_of_disjoint ha,hc,hd]
  obtain ⟨h,hm⟩ := one_absent he
  have hz : (0 : F) ∉ recentre h C := by
    intro hi
    obtain ⟨u,hu,hk⟩ := Finset.mem_image.mp hi
    have hf : h ∈ C ∪ D := Finset.mem_union.mpr (.inl (sub_eq_zero.mp hk ▸ hu))
    rw [hm] at hf
    exact Finset.notMem_erase h _ hf
  have hb : B y * capWave q (h*y) ≠ 0 := by
    refine mul_ne_zero ?_ (capWave_ne _ _)
    exact one_minor_ne v (by rw [hx,Finset.card_singleton,he]; decide)
  apply no_six_fibre (S := reflectKeys y Xᶜ) (c22ActualCRTPrimeRoot_isPrimitiveRoot q)
    ((centred_size h C).trans hc) (centred_apart h ha) hz
    (by rw [reflect_card,key_compl,hx])
  intro t ht u hu
  obtain ⟨x,hx',rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨z,hz',rfl⟩ := Finset.mem_image.mp hu
  apply mul_left_cancel₀ hb
  rw [← probe_spectrum q v.right,← probe_spectrum q v.right,
    signed_probe_eq ha hm v (Finset.mem_compl.mp hx'),
    signed_probe_eq ha hm v (Finset.mem_compl.mp hz')]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
