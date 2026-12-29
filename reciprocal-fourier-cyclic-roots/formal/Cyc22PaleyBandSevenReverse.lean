module

public import Cyc22PaleyBandSevenDirection
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

variable {q : C22ProjectiveRoot} {T p : Masks}

/-- At a genuine column extension, only the four-majority row type
points in reverse. Sorted rank on the actual (7,8) parent excludes the
would-be five-row majority paired with six opposite sites. -/
theorem column_reverse (h : T ∈ byColumn q) :
    (¬ BandVisit T) ↔ majority T.1 = 4 := by
  have ht := (Finset.mem_filter.mp h).1
  have hd := direction ht
  obtain ⟨p,hp,hf⟩ := column_iff.mp h
  have he := common_rows hp hf
  obtain ⟨hs,hfit,hl⟩ := Finset.mem_filter.mp hp
  obtain ⟨hu,hv⟩ := mem_shape.mp hs
  have hm : p.1.card ≤ p.2.card := by omega
  obtain ⟨hr,_,hd'⟩ := positive_bounds (q := q) (U := p.1) (V := p.2) hm hfit hl
  simp only [loss_sites] at hl
  obtain ⟨h₁,h₂,_⟩ := split_numbers p.1
  obtain ⟨h₃,h₄,_⟩ := split_numbers p.2
  have hc := (majority_bounds (mem_faces.mp hf).2.2).1
  have ha := (mem_shape.mp (Finset.mem_filter.mp ht).1).2
  obtain ⟨h₅,h₆,_⟩ := split_numbers T.2
  have hu' := congrArg majority he
  rw [hd.1]
  omega

/-- A second exterior site, even as a subset of three sites, would give
a positive nine-column restriction on these very same four-majority rows. -/
theorem four_height (ht : T ∈ positiveSites q 7 7) (hu : majority T.1 = 4) :
    (base q T).2.card ≤ 8 := by
  by_contra hn
  have hv := (mem_shape.mp (Finset.mem_filter.mp ht).1).2
  obtain ⟨W,hw,hs,hc⟩ := Finset.exists_subsuperset_card_eq
    (base_below q T).2 (by omega : T.2.card ≤ 9) (by omega)
  have hp := (columns ht hw).mpr hs
  rw [hc] at hp
  have h := (actual_nine_shape hp).2.1
  omega

/-- On a reverse square which has an extra column, the extension is unique. -/
theorem reverse_height (ht : T ∈ byColumn q) (h : ¬ BandVisit T) :
    ((base q T).2 \ T.2).card = 1 := by
  obtain ⟨hp,hg⟩ := Finset.mem_filter.mp ht
  have hc := four_height hp ((column_reverse ht).mp h)
  have hv := (mem_shape.mp (Finset.mem_filter.mp hp).1).2
  have he := Finset.card_sdiff_add_card_eq_card (base_below q T).2
  omega

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
