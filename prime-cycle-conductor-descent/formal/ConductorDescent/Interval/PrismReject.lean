module

public import ConductorDescent.Interval.PrismApply
import ConductorDescent.Interval.PrismMiddleCases
import ConductorDescent.Interval.PrismWideCases
import ConductorDescent.Interval.PrismSparseCases

/-!
# Exclusion of grade rows 0011 and 0111

All fourteen comparisons fail the same necessary condition
on the energy of grade one in the first row.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

open Finset Digits

theorem exclude {G : Type u} [Group G] [Fintype G] (n : Fintype.card G = 27) :
    ¬ Third.Occurs G mixed := by
  intro h
  obtain ⟨p,m,q⟩ := possible n h
  apply q
  simp only [profiles,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact case049033
  · exact case049114
  · exact case049141
  · exact case094033
  · exact case094114
  · exact case094141
  · exact case058015
  · exact case058051
  · exact case085015
  · exact case085051
  · exact case229015
  · exact case229051
  · exact case292015
  exact case292051

end ConductorDescent.Interval.Prism
