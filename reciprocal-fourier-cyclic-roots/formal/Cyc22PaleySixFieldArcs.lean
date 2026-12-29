module

public import Cyc22PaleySixFieldAffine
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

/-- Translated dilation of the given set of offsets. -/
@[expose] def arcs (h d : F) (S : Keys) : Keys := S.image (fun t => h+t*d)

theorem arc_card (h : F) {d : F} (hd : d ≠ 0) (S : Keys) : (arcs h d S).card = S.card :=
  Finset.card_image_of_injective _ (affine_inj h hd)

theorem arc_mem (h d : F) {S : Keys} {t : F} (ht : t ∈ S) : h+t*d ∈ arcs h d S :=
  Finset.mem_image.mpr ⟨t,ht,rfl⟩

/-- Four outer sites at opposite offsets of three and five steps. -/
@[expose] def outer (h d : F) : Keys := arcs h d {3,-3,5,-5}
/-- Three inner sites at the center and its two immediate neighbors. -/
@[expose] def inner (h d : F) : Keys := arcs h d {0,1,-1}

theorem arc_total (h : F) {d : F} (hd : d ≠ 0) :
    (outer h d ∪ inner h d).card = 7 := by
  have he (S T : Keys) : arcs h d (S ∪ T) = arcs h d S ∪ arcs h d T :=
    by unfold arcs; rw [Finset.image_union]
  rw [outer,inner,← he,arc_card h hd]
  decide

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
