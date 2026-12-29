module

public import Cyc22PlaneBorders

/-! All nonborder multiplicities without scanning sites or choosing a representative triple. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

theorem cyclic_multiplicity {a b c : F} (h : CycleView a b c) (mid : a + c = 2 * b)
    {e : Point} (he : Cube e) : interior a b c e = 1 := by
  have t := outer_weight (cycle_sep h) he
  obtain ⟨ha, hb, hc⟩ := cyclic_borders h
  rw [ha, hb, hc, cyclic_origin mid] at t
  simp only [weight] at t
  have hm : 8 * (interior a b c e : ℤ) = 8 := by linear_combination t
  omega

theorem source_formula {a b c : F} (h : SourceView a b c) {e : Point} (he : Cube e) :
    8 * (interior a b c e : ℤ) =
    8 + 2 * e.first - 2 * e.third - 2 * e.first * e.second - 2 * e.second * e.third +
      e.first * e.second * e.third * skew a b c := by
  have t := outer_weight (source_sep h) he
  obtain ⟨ha, hb, hc⟩ := source_borders h
  rw [ha, hb, hc] at t
  simp only [weight] at t
  linear_combination t

theorem source_skew {a b c : F} (h : SourceView a b c) :
    skew a b c = 4 ∨ skew a b c = -4 := by
  have pos := source_formula h (e := ⟨1, 1, 1⟩) (by simp [Cube])
  have neg := source_formula h (e := ⟨-1, -1, -1⟩) (by simp [Cube])
  norm_num at pos neg
  omega

/-- The abstract isometry switching the two possible source signs. -/
@[expose] def reflect (e : Point) : Point := ⟨-e.third, -e.second, -e.first⟩

theorem reflect_twice (e : Point) : reflect (reflect e) = e := by
  cases e
  simp [reflect]

theorem reflect_cube {e : Point} (h : Cube e) : Cube (reflect e) := by
  have step (x : ℤ) (a : x = 1 ∨ x = -1) : -x = 1 ∨ -x = -1 := by omega
  exact ⟨step _ h.2.2, step _ h.2.1, step _ h.1⟩

theorem reflected_formula {a b c : F} (h : SourceView a b c) (ht : skew a b c = -4)
    {e : Point} (he : Cube e) :
    8 * (interior a b c (reflect e) : ℤ) =
    8 + 2 * e.first - 2 * e.third - 2 * e.first * e.second - 2 * e.second * e.third +
      e.first * e.second * e.third * 4 := by
  have t := source_formula h (reflect_cube he)
  rw [ht] at t
  simp only [reflect] at t ⊢
  linear_combination t

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
