module

public import Cyc22DigitsLabelCentralFlatSectors
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

/-- The final component marks both supports, not a fifth bin. -/
structure Rates where
  /-- Integer weight for the bin with two zero coordinates. -/
  full : ℤ
  /-- Integer weight for the bin with only the first coordinate one. -/
  row : ℤ
  /-- Integer weight for the bin with only the second coordinate one. -/
  coord : ℤ
  /-- Integer weight for the bin with coordinates two and one. -/
  twoOne : ℤ
  /-- Integer weight for the separate paired contribution. -/
  paired : ℤ

/-- Target coefficients grouped only by physical b,e,r. The
Paley and shifted subcases are not assumed mutually exhaustive
by this definition; proving a SectorCheck requires that proof. -/
@[expose] def rates (i : Fin 8) : Rates :=
  match i.val with
  | 0 => ⟨4840,3*4840,0,6*4840,0⟩
  | 1 => ⟨(12+2+3)*24200,3*24200,0,6*24200,(12+2)*24200⟩
  | 2 => ⟨600160,493680,87120,1045440,0⟩
  | 3 => ⟨290400,0,0,0,290400⟩
  | 4 => ⟨96800+242000,0,0,0,96800+242000⟩
  | 5 => ⟨145200,77440,77440,174240,0⟩
  | 6 => ⟨871200+48400,387200,387200+48400,871200,0⟩
  | _ => ⟨1597200+96800,0,677600,0,919600+96800⟩

/-- Weighted combination of four bin values and the paired contribution. -/
@[expose] def bill (a : Rates) (f : ℕ × ℕ → ℤ) (z : ℤ) : ℤ :=
  a.full * f (0,0) + a.row * f (1,0) + a.coord * f (0,1) +
    a.twoOne * f (2,1) + a.paired * z

/-- One exact finite obligation on original ordered masks.
For all f excludes unlisted bins. The independent variable z
simultaneously requires the exact paired-support count. -/
abbrev SectorCheck (q : C22ProjectiveRoot) (i : Fin 8) : Prop :=
  ∀ (f : ℕ × ℕ → ℤ) (z : ℤ),
    (∑ p ∈ sectorMasks q i, taggedPrice q f z p) = bill (rates i) f z

theorem sector_total (f : ℕ × ℕ → ℤ) (z : ℤ) :
    (∑ i : Fin 8, bill (rates i) f z) =
      4404400 * f (0,0) + 1045440 * f (1,0) + 1277760 * f (0,1) +
        2265120 * f (2,1) + 1984400 * z := by
  have h₀ : (∑ i : Fin 8, (rates i).full) = 4404400 := by
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]; decide
  have h₁ : (∑ i : Fin 8, (rates i).row) = 1045440 := by
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]; decide
  have h₂ : (∑ i : Fin 8, (rates i).coord) = 1277760 := by
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]; decide
  have h₃ : (∑ i : Fin 8, (rates i).twoOne) = 2265120 := by
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]; decide
  have h₄ : (∑ i : Fin 8, (rates i).paired) = 1984400 := by
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]; decide
  simp only [bill,Finset.sum_add_distrib,← Finset.sum_mul,h₀,h₁,h₂,h₃,h₄]

theorem direct_of_sectors {q : C22ProjectiveRoot} (h : ∀ i, SectorCheck q i) :
    FrontHistogram q ∧ FrontJoint q := by
  have hr (f : ℕ × ℕ → ℤ) (z : ℤ) :
      (∑ p ∈ front q, taggedPrice q f z p) =
        4404400 * f (0,0) + 1045440 * f (1,0) + 1277760 * f (0,1) +
          2265120 * f (2,1) + 1984400 * z := by
    rw [← sector_partition q (taggedPrice q f z),← sector_total f z]
    exact Finset.sum_congr rfl (fun i _ => h i f z)
  constructor
  · intro f
    simpa only [tagged_marginal,mul_zero,add_zero] using hr f 0
  · have hj := hr (fun _ => 0) 1
    rw [tagged_joint] at hj
    unfold FrontJoint
    omega

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
