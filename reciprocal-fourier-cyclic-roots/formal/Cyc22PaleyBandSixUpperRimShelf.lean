module

public import Cyc22PaleyBandSixUpperRimReflection
public import Cyc22PaleyBandSixMirrors
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Prod

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SixField
  renaming normD → short

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Upper

open IntegralJet

namespace Rim

open Tied

variable {M P : Keys} {a b c d A B : F} {f g : Tape}

theorem free_pair (k : F) (i : Fin 5) (hd : Disjoint P short) :
    k+fourRay i ∉ arcs k (fourRay i) P := by
  intro h
  obtain ⟨x,hx,he⟩ := Finset.mem_image.mp h
  have en : x = 1 := affine_inj k (four_ray_ne i) (he.trans (by simp))
  exact Finset.disjoint_left.mp hd hx (en.symm ▸ (by decide : (1:F) ∈ short))

theorem shelf_entry (k : F) (i : Fin 5) (t : Bool) (hp : P.card = 4)
    (hd : Disjoint P short) (h : Quartic P 0 A 0 B) :
    facing (arcs k (fourRay i) P) (shorter k (fourRay i)) t ∈ Finset.univ.image shelf := by
  obtain ⟨u,hu⟩ := Return.arms_at k (four_ray_ne i) hp h
  have he := free_pair k i hd
  rw [hu,arms,Finset.mem_union] at he
  have h₁ : i ≠ u.val.1 := fun e => he (.inl (by rw [← e]; exact Finset.mem_insert_self _ _))
  have h₂ : i ≠ u.val.2 := fun e => he (.inr (by rw [← e]; exact Finset.mem_insert_self _ _))
  rw [hu]
  exact Finset.mem_image.mpr ⟨(k,t,⟨u,⟨i,h₁,h₂⟩⟩),Finset.mem_univ _,rfl⟩

theorem even_entry (z k : F) (i : Fin 5) (r t : Bool)
    (h : NonPaley M P a b c d A B f g) (hx : Quintic M 0 a 0 c 0) :
    (facing (arcs z (fourRay i)⁻¹ M) {z} r,
      facing (arcs k (fourRay i) P) (shorter k (fourRay i)) t) ∈ evenPairs := by
  rw [evenPairs,Finset.mem_product]
  exact ⟨crown_entry z (inv_ne_zero (four_ray_ne i)) r h.rows hx,
    shelf_entry k i t h.cols h.apart h.col_poly⟩

end Rim

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
