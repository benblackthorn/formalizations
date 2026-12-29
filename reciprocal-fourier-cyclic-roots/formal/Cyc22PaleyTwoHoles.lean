module

public import Cyc22PaleyNormalize
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

theorem normalized_split {C D : Keys} {h k : F} (b : TwoHoles C D h k) :
    SplitNine (normalKeys h k C) (normalKeys h k D) := by
  have hi := twoCoord_inj b.distinct
  refine ⟨by rw [normalKeys,Finset.card_image_of_injective C hi,b.big],
    by rw [normalKeys,Finset.card_image_of_injective D hi,b.small],?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro i hc hd
    exact Finset.disjoint_left.mp b.apart ((mem_normalKeys b.distinct).mp hc)
      ((mem_normalKeys b.distinct).mp hd)
  · apply Finset.ext
    intro i
    rw [Finset.mem_union,mem_normalKeys b.distinct,mem_normalKeys b.distinct,
      ← Finset.mem_union,b.missing,interiorNine]
    have h₀ : twoLift h k i = h ↔ i = 0 := by
      simpa only [lift_first] using (show twoLift h k i = twoLift h k 0 ↔
        i = 0 from (twoLift_inj b.distinct).eq_iff)
    have h₁ : twoLift h k i = k ↔ i = 1 := by
      simpa only [lift_second] using (show twoLift h k i = twoLift h k 1 ↔
        i = 1 from (twoLift_inj b.distinct).eq_iff)
    simp only [Finset.mem_erase,Finset.mem_univ,ne_eq,h₀,h₁]

/-- Reflected complement of the sites rescaled by the distance between holes. -/
@[expose] def normalSites (h k y : F) (X : Keys) : Keys :=
  pushed (reflectKeys y Xᶜ) (k-h)

theorem normalSites_size {h k : F} (hn : h ≠ k) (y : F) {X : Keys} (hx : X.card = 6) :
    (normalSites h k y X).card = 5 := by
  have hi : Function.Injective (fun i : F => i*(k-h)) :=
    fun _ _ e => mul_right_cancel₀ (sub_ne_zero.mpr hn.symm) e
  rw [normalSites,pushed,Finset.card_image_of_injective _ hi,reflect_card,key_compl,hx]

theorem normalSites_view {h k y t : F} {X : Keys} (ht : t ∈ normalSites h k y X) :
    ∃ x ∉ X, t = (y-x)*(k-h) := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
  exact ⟨x,Finset.mem_compl.mp hx,rfl⟩

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
