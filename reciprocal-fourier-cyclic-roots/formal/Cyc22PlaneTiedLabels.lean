module

public import Cyc22PlaneFiberSizes

/-! Multiplicity equality for every integer point, including absent points and tied labels. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

theorem cycle_inside {a b c : F} (h : CycleView a b c) (m : a + c = 2 * b) (e : Point) :
    interior a b c e = mass Finset.univ cycleCopies e := by
  by_cases he : Cube e
  · exact (cyclic_multiplicity h m he).trans (abstract_cycle he).symm
  · have n : interior a b c e = 0 :=
      outside_zero (s := ({a, b, c} : Keys)ᶜ) (v := viewAt a b c)
        (fun _ hx => inside_cube hx) he
    exact n.trans (outside_zero (fun i _ => copies_inside.1 i) he).symm

theorem source_inside {a b c : F} (h : SourceView a b c) (m : skew a b c = 4) (e : Point) :
    interior a b c e = mass Finset.univ sourceCopies e := by
  by_cases he : Cube e
  · have t := source_formula h he
    rw [m] at t
    have l := abstract_source he
    omega
  · have n : interior a b c e = 0 :=
      outside_zero (s := ({a, b, c} : Keys)ᶜ) (v := viewAt a b c)
        (fun _ hx => inside_cube hx) he
    exact n.trans (outside_zero (fun i _ => copies_inside.2 i) he).symm

theorem opposite_inside {a b c : F} (h : SourceView a b c) (m : skew a b c = -4) (e : Point) :
    interior a b c (reflect e) = mass Finset.univ sourceCopies e := by
  by_cases he : Cube e
  · have t := reflected_formula h m he
    have l := abstract_source he
    omega
  · have n : interior a b c (reflect e) = 0 :=
      outside_zero (s := ({a, b, c} : Keys)ᶜ) (v := viewAt a b c)
        (fun _ hx => inside_cube hx) (reflected_not_cube he)
    exact n.trans (outside_zero (fun i _ => copies_inside.2 i) he).symm

theorem cycle_mass {a b c : F} (h : CycleView a b c) (m : a + c = 2 * b) (e : Point) :
    mass Finset.univ (viewAt a b c) e = mass Finset.univ cycleCloud e := by
  obtain ⟨x, y, z⟩ := cyclic_borders h
  rw [actual_split (cycle_sep h), x, y, z, cycle_inside h m, cycleCloud, abstract_split]
  rfl

theorem source_mass {a b c : F} (h : SourceView a b c) (m : skew a b c = 4) (e : Point) :
    mass Finset.univ (viewAt a b c) e = mass Finset.univ sourceCloud e := by
  obtain ⟨x, y, z⟩ := source_borders h
  rw [actual_split (source_sep h), x, y, z, source_inside h m, sourceCloud, abstract_split]
  rfl

theorem opposite_mass {a b c : F} (h : SourceView a b c) (m : skew a b c = -4) (e : Point) :
    mass Finset.univ (fun i => reflect (viewAt a b c i)) e =
      mass Finset.univ sourceCloud e := by
  obtain ⟨x, y, z⟩ := source_borders h
  rw [reflected_mass, actual_split (source_sep h), x, y, z, opposite_inside h m,
    sourceCloud, abstract_split]
  simp only [← reflected_hit]
  change hit e (sourceRim 2) + (hit e (sourceRim 1) + hit e (sourceRim 0)) +
    mass Finset.univ sourceCopies e = _
  omega

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
