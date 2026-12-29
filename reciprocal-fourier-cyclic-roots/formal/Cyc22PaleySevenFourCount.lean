module

public import Cyc22PaleySevenFourLabels
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence renaming FourRow → Tag

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenField.FourRow

open SixField

variable {q : C22ProjectiveRoot}

/-- Positive seven-by-eight masks whose row majority is four. -/
@[expose] def branch (q : C22ProjectiveRoot) :=
  (positiveSites q 7 8).filter fun p => majority p.1 = 4

theorem in_branch {p : Shore × Shore} :
    p ∈ branch q ↔ p ∈ positiveSites q 7 8 ∧ majority p.1 = 4 :=
  Finset.mem_filter

theorem physical (law : ExistsLaw q) (r s : Tag) : (rows r,cols s) ∈ branch q := by
  refine in_branch.mpr ⟨Finset.mem_filter.mpr
    ⟨mem_shape.mpr ⟨(rows_stats r).1,(cols_stats s).1⟩,pair_fit r s,?_⟩,(rows_stats r).2.1⟩
  rcases r with ⟨k,i,b⟩
  rcases s with ⟨z,j,c⟩
  obtain ⟨A,B,g⟩ := law k z (four_ray_ne i) (four_ray_ne j)
  cases b <;> cases c
  · apply positive_of_channels (A := A) (B := B)
    simpa only [rows,cols,chooseSide,pack_even,pack_odd] using g
  · apply positive_of_channels (A := A) (B := -B)
    simpa only [rows,cols,chooseSide,pack_even,pack_odd] using g.exchange
  · apply positive_of_channels (A := B) (B := A)
    simpa only [rows,cols,chooseSide,pack_even,pack_odd] using g.swap
  · apply positive_of_channels (A := B) (B := -A)
    simpa only [rows,cols,chooseSide,pack_even,pack_odd] using g.swap.exchange

theorem image_iff {p : Masks} :
    p ∈ Finset.univ.image pair ↔ ∃ c : Tag × Tag, pair c = p :=
  Finset.mem_image.trans (by simp)

private theorem in_image (need : WideLaw q) {p : Masks} (hp : p ∈ branch q) :
    ∃ c : Tag × Tag, pair c = p := by
  cases p with
  | mk U V => exact decode need (in_branch.mp hp).1 (in_branch.mp hp).2

theorem exact_image (need : WideLaw q) (give : ExistsLaw q) :
    branch q = Finset.univ.image pair := by
  apply Finset.ext
  intro p
  exact Iff.trans ⟨in_image need,fun h => h.elim fun c e =>
    e ▸ (show pair c ∈ branch q from physical give c.1 c.2)⟩ image_iff.symm

theorem count_of_relations (need : WideLaw q) (give : ExistsLaw q) :
    (branch q).card = 12100 := by
  rw [exact_image need give,Finset.card_image_of_injective _ pair_inj,Finset.card_univ]
  change Fintype.card ((F × Fin 5 × Bool) × (F × Fin 5 × Bool)) = 12100
  simp only [Fintype.card_prod,ZMod.card,Fintype.card_fin,Fintype.card_bool]

end SevenField.FourRow

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
