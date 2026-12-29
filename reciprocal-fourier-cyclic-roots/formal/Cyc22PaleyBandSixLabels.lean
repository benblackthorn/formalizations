module

public import Cyc22PaleyBandSixReflect
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

/-- Radii are unoriented, two radii on a common parity are sorted.
On opposite parities they are ordered and are not sorted. -/
abbrev Twin := {p : Fin 5 × Fin 5 // p.1 < p.2}
/-- Ordered pair of distinct radius indices. -/
abbrev Fork := @Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.FourOffsets
/-- Index distinct from both entries of a twin. -/
abbrev Free (t : Twin) := {l : Fin 5 // l ≠ t.val.1 ∧ l ≠ t.val.2}

/-- Center, orientation and twin parameters for a crown. -/
abbrev Crown := F × Bool × Twin
/-- Center and orientation with a twin and a free radius. -/
abbrev Shelf := F × Bool × (Σ t : Twin, Free t)
/-- Center and orientation with a twin and an additional radius. -/
abbrev Brace := F × Bool × Twin × Fin 5
/-- Center and ordered pair of distinct directions. -/
abbrev Heart := F × Fork

/-- Oriented crown mask containing the central site. -/
@[expose] def crown : Crown → Shore
  | (z,b,t) => facing (insert z (arms z t.val.1 t.val.2)) {z} b

/-- Oriented shelf mask from the paired arms and a free radius. -/
@[expose] def shelf : Shelf → Shore
  | (z,b,⟨t,l⟩) => facing (arms z t.val.1 t.val.2) (fourWings z l.val) b

/-- Oriented brace mask from two arms and a further radius. -/
@[expose] def brace : Brace → Shore
  | (z,b,t,l) => facing (arms z t.val.1 t.val.2) (fourWings z l) b

/-- Mask packed from two triples sharing a center. -/
@[expose] def heart : Heart → Shore
  | (z,t) => pack (fourTriple z t.val.1) (fourTriple z t.val.2)

theorem twin_count : Fintype.card Twin = 10 := by decide
theorem fork_count : Fintype.card Fork = 20 := by decide

theorem free_count (t : Twin) : Fintype.card (Free t) = 3 := by
  let S : Finset (Fin 5) := {t.val.1,t.val.2}
  have hs : S.card = 2 := Finset.card_eq_two.mpr ⟨_,_,t.property.ne,rfl⟩
  have h : Fintype.card (Free t) = (Sᶜ).card := by
    apply Fintype.card_of_subtype
    intro l
    simp [S]
  rw [h,Finset.card_compl,hs,Fintype.card_fin]

theorem crown_count : Fintype.card Crown = 220 := by
  simp only [Crown,Fintype.card_prod,ZMod.card,Fintype.card_bool,twin_count]

theorem shelf_count : Fintype.card Shelf = 660 := by
  have ht : Fintype.card (Σ t : Twin, Free t) = 30 := by
    rw [Fintype.card_sigma]
    simp only [free_count,Finset.sum_const,Finset.card_univ,twin_count]; decide
  simp only [Shelf,Fintype.card_prod,ZMod.card,Fintype.card_bool,ht]

theorem brace_count : Fintype.card Brace = 1100 := by
  simp only [Brace,Fintype.card_prod,ZMod.card,Fintype.card_bool,twin_count,
    Fintype.card_fin]

theorem heart_count : Fintype.card Heart = 220 := by
  simp only [Heart,Fintype.card_prod,ZMod.card,fork_count]

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
