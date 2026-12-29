module

public import BHT11DirectRestriction

import BHT11DirectRank
import Mathlib.LinearAlgebra.Dimension.Finrank

public section

noncomputable section
namespace BHT11Direct.Sectors
open Module

/-- Complex row equations for the original matrix alone. -/
abbrev Once (q p r : ℕ) [NeZero q] [NeZero p] (ζ η : ℂ) :=
  rows (q := q) ζ η p r (fun _ => 1) (fun u => u = 1)

/-- Complex row equations imposed simultaneously for every unit twist. -/
abbrev Every (q p r : ℕ) [NeZero q] [NeZero p] (ζ η : ℂ) :=
  rows (q := q) ζ η p r (fun u => (u : ZMod q).val) (fun _ => True)

variable {q p : ℕ} {ζ η : ℂ} [NeZero q] [NeZero p]

theorem dims (χ : Characters q p ζ η) (ρ : ZMod q →+* ZMod p)
    (rep : ∀ t : ZMod q, (t.val : ZMod q) = t) (r : ℕ) :
    finrank ℂ ↥(Once q p r ζ η) = finrank ℂ ↥(Single ζ η ρ r) ∧
    finrank ℂ ↥(Every q p r ζ η) = finrank ℂ ↥(Joint ζ η ρ r) := by
  constructor
  · exact (restriction χ ρ (fun _ => 1) (fun u => u = 1)
      (by intro u h; subst u; simp) r).finrank_eq
  · exact (restriction χ ρ (fun u => (u : ZMod q).val) (fun _ => True)
      (fun u _ => rep (u : ZMod q)) r).finrank_eq

variable [Fintype ((ZMod q)ˣ)]

theorem complex_rank (χ : Characters q p ζ η) (ρ : ZMod q →+* ZMod p)
    (rep : ∀ t : ZMod q, (t.val : ZMod q) = t) (two : (2 : ZMod q) ≠ 0) (r : ℕ) :
    finrank ℂ ↥(Every q p r ζ η) +
      (Fintype.card ((ZMod q)ˣ))^2 * (Fintype.card ((ZMod q)ˣ) - 2) * (p^r)^2 ≤
      finrank ℂ ↥(Once q p r ζ η) := by
  rw [(dims χ ρ rep r).1,(dims χ ρ rep r).2]
  exact sector_rank χ.clock χ.base χ.base_inj (fun t => ⟨t.val,rep t⟩) two ρ r

theorem complex_uniform (χ : Characters q p ζ η) (ρ : ZMod q →+* ZMod p)
    (rep : ∀ t : ZMod q, (t.val : ZMod q) = t) (two : (2 : ZMod q) ≠ 0)
    (v : Miss q) (r : ℕ) :
    (q^2 * p^r)^2 ≤ q^4 * (finrank ℂ ↥(Once q p r ζ η) - finrank ℂ ↥(Every q p r ζ η)) := by
  rw [(dims χ ρ rep r).1,(dims χ ρ rep r).2]
  exact sector_uniform χ.clock χ.base χ.base_inj (fun t => ⟨t.val,rep t⟩) two v ρ r

end BHT11Direct.Sectors
