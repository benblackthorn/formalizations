module

public import Cyc22DigitsLabelCentralFlatQuadCross

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {h r v a : F} {d : Bool} {T Y D : Keys}
  {y t : Quartet} {z : Four ℂ} {A B : Signal}

/-- Mask pair formed from two quartets and the physical column data. -/
abbrev grid (b c : Bool) (h : F) (d : Bool) (y t : Quartet) : Masks :=
  (pairedRow b (positions t) (positions y),physicalColumn (c,h,d))

theorem paired_grid (b c : Bool) (h : F) (d : Bool) (y t : Quartet) :
    other (grid b c h d y t) = grid (!b) (!c) h d t y := by
  rw [grid,other]
  simp only [paired_swap,physical_flip]

/-- Jacobi on the actual equal square; neither side is conjugated. -/
theorem mirror_actual (q : C22ProjectiveRoot) (b c : Bool) (h : F) (d : Bool)
    (hy : Separated y) (ht : Separated t) :
    (c22OrderedFourierMinor q (grid (!b) (!c) h d t y).1
      (grid (!b) (!c) h d t y).2).rank =
    (c22OrderedFourierMinor q (grid b c h d y t).1 (grid b c h d y t).2).rank := by
  rw [← paired_grid]
  exact eleven_compl q (four_data b (four_sites ht) (four_sites hy)).1
    (physical_data (c,h,d)).1

theorem mirror_exists (q : C22ProjectiveRoot) (d : Bool) (hy : Separated y)
    (ht : Separated t) :
    (∃ z, Quiet4 q d t (positions y) z) ↔ (∃ z, Quiet4 q d y (positions t) z) := by
  rw [← rank_form q (!true) (!true) 0 d (four_sites hy) ht,
    ← rank_form q true true 0 d (four_sites ht) hy]
  exact iff_of_eq (congrArg (fun n : ℕ => n = 10) (mirror_actual q true true 0 d hy ht))

/-- Existence of a quiet four-entry signal with zero total. -/
abbrev CentreZero (q : C22ProjectiveRoot) (d : Bool) (y t : Quartet) : Prop :=
  ∃ z, Quiet4 q d y (positions t) z ∧ total4 z = 0

theorem actual_split (q : C22ProjectiveRoot) (b c : Bool) (h : F) (d : Bool)
    (hy : Separated y) (ht : Separated t) :
    grid b c h d y t ∈ sectorMasks q 5 ↔ CentreZero q d y t ∨ CentreZero q d t y := by
  rw [grid,five_form q b c h d (four_sites ht) hy]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨w,hw⟩ := (mirror_exists q d hy ht).mpr ⟨z,hz⟩
    exact (paired_zero hz hw).imp (fun h₀ => ⟨z,hz,h₀⟩) (fun h₀ => ⟨w,hw,h₀⟩)
  rintro (⟨z,hz,_⟩|⟨w,hw,_⟩)
  · exact ⟨z,hz⟩
  exact (mirror_exists q d hy ht).mp ⟨w,hw⟩

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
