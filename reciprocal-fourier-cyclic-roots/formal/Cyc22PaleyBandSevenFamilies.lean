module

public import Cyc22PaleyBandSevenContacts
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

variable {q : C22ProjectiveRoot} {T : Masks}

/-- Ordered, not quotiented. The column class has at least one actual
extra zero; the row class has at least one actually deletable Fourier tag. -/
@[expose] def byColumn (q : C22ProjectiveRoot) :=
  (positiveSites q 7 7).filter fun T => 7 < (base q T).2.card

/-- Positive seven-by-seven masks whose base contains fewer than seven rows. -/
@[expose] def byRow (q : C22ProjectiveRoot) :=
  (positiveSites q 7 7).filter fun T => (base q T).1.card < 7

theorem row_iff : T ∈ byRow q ↔ ∃ p ∈ positiveSites q 6 7, T ∈ faces 7 p := by
  constructor
  · intro h
    obtain ⟨ht,hr⟩ := Finset.mem_filter.mp h
    have hs : base q T ∈ shape 6 7 := mem_shape.mpr (by
      rcases possibilities ht with h|h
      · exact h
      · omega)
    have hb := base_below q T
    exact ⟨_,(interval ht hb hs).mpr ⟨Finset.Subset.refl _,Finset.Subset.refl _⟩,
      mem_faces.mpr ⟨(Finset.mem_filter.mp ht).1,hb⟩⟩
  · rintro ⟨p,hp,hf⟩
    have ht := lift_face (m := 6) (n := 7) (by decide) (by decide) hp hf
    have hs := (Finset.mem_filter.mp hp).1
    have hb := (interval ht (mem_faces.mp hf).2 hs).mp hp
    have hr := Finset.card_le_card hb.1
    have hu := (mem_shape.mp hs).1
    exact Finset.mem_filter.mpr ⟨ht,by omega⟩

theorem column_iff : T ∈ byColumn q ↔ ∃ p ∈ positiveSites q 7 8, T ∈ faces 7 p := by
  constructor
  · intro h
    obtain ⟨ht,hc⟩ := Finset.mem_filter.mp h
    have hs := (Finset.mem_filter.mp ht).1
    have hv := (mem_shape.mp hs).2
    have hb := (base_below q T).2
    have he := Finset.card_sdiff_add_card_eq_card hb
    obtain ⟨c,hc'⟩ := Finset.card_pos.mp
      (show 0 < ((base q T).2 \ T.2).card by omega)
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hc'
    have hW : T.2 ⊆ insert c T.2 := Finset.subset_insert _ _
    have hg := (columns ht hW).mpr (Finset.insert_subset h₁ hb)
    rw [Finset.card_insert_of_notMem h₂,hv] at hg
    exact ⟨_,hg,mem_faces.mpr ⟨hs,Finset.Subset.refl _,hW⟩⟩
  · rintro ⟨p,hp,hf⟩
    have ht := lift_face (m := 7) (n := 8) (by decide) (by decide) hp hf
    have hs := (Finset.mem_filter.mp hp).1
    have hb := (interval ht (mem_faces.mp hf).2 hs).mp hp
    have hc := Finset.card_le_card hb.2
    have hv := (mem_shape.mp hs).2
    exact Finset.mem_filter.mpr ⟨ht,by omega⟩

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
