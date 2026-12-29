module

public import Cyc22RestSigned

/-! Compare original labels through the two keyed projections, without a site table. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Seed

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- Parity and residue read from a seed site. -/
@[expose] def readSite (i : Fin 22) : Fin 2 × F :=
  (c22ActualSiteParity i, c22ActualSiteResidue i)

/-- Site label reconstructed from a pair of coordinates. -/
@[expose] def label (x : Fin 2 × F) : Fin 22 := c22ActualSiteAtCRT x.1 x.2

theorem label_read (i : Fin 22) : label (readSite i) = i := site_key i

theorem read_label (x : Fin 2 × F) : readSite (label x) = x := by
  have hi : Function.Injective readSite := Function.LeftInverse.injective label_read
  have hu : Finset.univ.image readSite = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, field_size]
  have hx : x ∈ Finset.univ.image readSite := by rw [hu]; exact Finset.mem_univ _
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  rw [label_read]

/-- Site set with separate prescribed even and odd residues. -/
@[expose] def make (X Y : Keys) : Shore :=
  Finset.univ.filter fun i =>
    (if (readSite i).1 = 0 then (readSite i).2 ∈ X else (readSite i).2 ∈ Y)

theorem make_zero (X Y : Keys) : keys (make X Y) 0 = X := by
  ext x
  rw [mem_keys]
  change label (0,x) ∈ make X Y ↔ x ∈ X
  simp [make, read_label]

theorem make_one (X Y : Keys) : keys (make X Y) 1 = Y := by
  ext x
  rw [mem_keys]
  change label (1,x) ∈ make X Y ↔ x ∈ Y
  simp [make, read_label]

theorem affine_inj (y : F) {m : F} (hm : m ≠ 0) :
    Function.Injective (fun r => y+m*r) := fun _ _ h => mul_left_cancel₀ hm (add_left_cancel h)

theorem copy_card (S : Keys) (y : F) {m : F} (hm : m ≠ 0) :
    (copy y m S).card = S.card :=
  Finset.card_image_of_injective S (affine_inj y hm)

theorem copy_mem {S : Keys} (y : F) {m : F} (hm : m ≠ 0) (r : F) :
    y+m*r ∈ copy y m S ↔ r ∈ S := by
  constructor
  · intro h
    obtain ⟨t, ht, he⟩ := Finset.mem_image.mp h
    exact affine_inj y hm he ▸ ht
  · exact fun h => into h

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Seed
