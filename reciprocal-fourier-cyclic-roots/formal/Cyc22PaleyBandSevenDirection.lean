module

public import Cyc22PaleyBandSevenTally
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

variable {q : C22ProjectiveRoot} {T p : Masks}

/-- At positive square rank exactly one of the two orders qualifies.
The strict threshold involves the actual second-shore doubles. -/
theorem direction (ht : T ∈ positiveSites q 7 7) :
    (BandVisit T ↔ majority T.2 < majority T.1) ∧
    (BandVisit T.swap ↔ majority T.1 < majority T.2) ∧
    majority T.1 ≠ majority T.2 := by
  obtain ⟨hs,hf,hl⟩ := Finset.mem_filter.mp ht
  obtain ⟨hu,hv⟩ := mem_shape.mp hs
  have hi : Interior T := by
    by_contra hh
    rw [loss_sites,rank_of_edge q hf hh] at hl
    omega
  have hn : bandMinority T.1 ≠ bandMinority T.2 := by
    intro he
    have hr := equal_minority_rank q T.1 T.2 (hu.trans hv.symm) he
    rw [loss_sites,hr] at hl
    omega
  simp only [BandVisit,Prod.swap,Interior,bandMinority] at hi hn ⊢
  omega

/-- Each extension of an actual (6,7) parent is reverse. It matters
that the admitted (6,7) family only has the balanced-row orientation. -/
theorem row_reverse (h : T ∈ byRow q) :
    majority T.1 = 4 ∧ majority T.2 = 5 ∧ BandVisit T.swap ∧ ¬ BandVisit T := by
  have hd := direction (Finset.mem_filter.mp h).1
  obtain ⟨p,hp,hT⟩ := row_iff.mp h
  obtain ⟨⟨r,s⟩,rfl⟩ := SixField.decode hp
  obtain ⟨ht,hr,hc⟩ := mem_faces.mp hT
  obtain ⟨u,v⟩ := mem_shape.mp ht
  change SixField.rowMask r ⊆ T.1 at hr
  change T.2 ⊆ SixField.colMask s at hc
  obtain ⟨a,b,_⟩ := SixField.row_data r
  obtain ⟨d,e,_⟩ := SixField.col_data s
  have hh := (majority_bounds hr).2
  have he := Finset.eq_of_subset_of_card_le hc (by omega)
  have ha : majority T.1 = 4 := by
    obtain ⟨a',b',_⟩ := split_numbers T.1
    omega
  have hb : majority T.2 = 5 := by rw [he,e]
  exact ⟨ha,hb,hd.2.1.mpr (by omega),fun ht' => by
    have := hd.1.mp ht'
    omega⟩

theorem common_rows (hp : p ∈ positiveSites q 7 8) (hT : T ∈ faces 7 p) :
    p.1 = T.1 := by
  have hs := (mem_shape.mp (Finset.mem_filter.mp hp).1).1
  obtain ⟨ht,hb,_⟩ := mem_faces.mp hT
  have hu := (mem_shape.mp ht).1
  exact Finset.eq_of_subset_of_card_le hb (by omega)

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
