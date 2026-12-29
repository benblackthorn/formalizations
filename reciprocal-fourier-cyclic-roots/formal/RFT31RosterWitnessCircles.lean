module

public import RFT31RosterWitnessRows
import RFT31PrintedCompactFullConformance
import RFT31OriginalSixPackage
import RFT31FaceReceive
import RFT31PrintedOrdinalTracking
import RFT31RosterTorsion
import RFT31EighteenMovement
import Mathlib.Data.Set.Finite.Lattice

/-! Concrete circle parameters and actual torsion pairs for the printed roster.
The marked cases use a primitive twelfth root. The unmarked tests use a
primitive sixtieth root and a root chosen outside the finite exception set. -/

public section
open Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Further
  renaming root26 → frequency

noncomputable section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.Numbered
namespace Examples

open NinthRoster NinthRoster.LaurentImages TorsionPoint Action
open ThreePower.Circle.ShortWindow (point)
open RFT31.OriginalSix.Pilot.FaceBridge (candidate_package route18)

/-- The original eighteen targets at a fixed primitive sixtieth root. -/
abbrev display : Lists := originalDisplay (point 60)

/-- This root supplies the colours and the off-exception parameter. -/
theorem sixtieth : IsPrimitiveRoot (point 60) 60 :=
  Complex.isPrimitiveRoot_exp 60 (by decide)

/-- The off-twelfth-root claim excludes this parameter. No failure of finiteness is asserted. -/
theorem twelfth : IsPrimitiveRoot (point 12) 12 :=
  Complex.isPrimitiveRoot_exp 12 (by decide)

/-- The same parameter satisfies the orbit norm and finite-order conditions. -/
theorem marked_parameter :
    ‖point 12‖ = 1 ∧ IsOfFinOrder (point 12) ∧ point 12 ^ 12 = 1 :=
  ⟨Complex.norm_eq_one_of_pow_eq_one twelfth.pow_eq_one (by decide),
    twelfth.isOfFinOrder (by decide), twelfth.pow_eq_one⟩

/-- The original table supplies normalized torsion rows before any orbit move. -/
private theorem torsion_data : allTorsion display := by
  have pack := candidate_package sixtieth
  exact torsionAfterMap (readTable sixtieth pack.1).1 ⟨route18, pack.2.2.1⟩

/-- Swap the two shores, reverse the second and shift the time origins independently. -/
@[expose] def frame : Frame := ⟨1, true, id, fun b => if b then 1 else 2⟩

/-- An actual point of the labelled orbit after the signed time change. -/
abbrev moved (F : Presentation) : Point := view frame (F (point 12))

/-- The same point supplies both hypotheses of the orbit implication. -/
private theorem moved_point {F : Presentation} (h : torsionEnds (F (point 12))) :
    inOrbit F (moved F) ∧ torsionPair (moved F) :=
  ⟨⟨point 12, marked_parameter.1, frame, rfl⟩, fun b j => (movedTorsion frame h b).2.1 j⟩

/-- Target one is unmarked. Its moved pair is in the orbit and has finite-order letters. -/
theorem unmarked_orbit :
    let F := display.circle 1
    inOrbit F (moved F) ∧ torsionPair (moved F) ∧ fixedRows (moved F) := by
  have h := moved_point (F := display.circle 1) (torsion_data.2 1 _ marked_parameter.2.1)
  have core := printed_compact_full_conforms.1.2.2.1 (point 60) sixtieth
  exact ⟨h.1, h.2, core.1 1 _ h.1 h.2⟩

/-- Test the off-twelfth-root conclusion on both kinds of supplied presentation. -/
theorem supplied_points :
    IsOfFinOrder (point 60) ∧ point 60 ^ 12 ≠ 1 ∧
      schemes (point 26) (supplied display (.inl 0) (point 60)) ∧
      schemes (point 26) (supplied display (.inr 0) (point 60)) := by
  have ht := sixtieth.isOfFinOrder (by decide)
  have hn : point 60 ^ 12 ≠ 1 := sixtieth.pow_ne_one_of_pos_of_lt (by decide) (by decide)
  have core := printed_compact_full_conforms.1.2.2.1 (point 60) sixtieth
  have h := (core.2 (point 26) frequency).1
  exact ⟨ht, hn, h (.inl 0) _ ht hn, h (.inr 0) _ ht hn⟩

/-- Use the very exception set supplied by the theorem. An order larger than all
the orders in that finite set gives a unit parameter outside it. -/
theorem generic_point :
    let F := display.circle 1
    ∃ E : Set ℂ, E.Finite ∧
      (∀ t : ℂ, ‖t‖ = 1 → t ∉ E → schemes (point 26) (F t)) ∧
      ∃ n : ℕ, 12 < n ∧ IsPrimitiveRoot (point n) n ∧
        ‖point n‖ = 1 ∧ point n ∉ E ∧ schemes (point 26) (F (point n)) := by
  have core := printed_compact_full_conforms.1.2.2.1 (point 60) sixtieth
  obtain ⟨E, he, apply_at⟩ := (core.2 (point 26) frequency).2 1
  obtain ⟨m, bound⟩ := (he.image orderOf).bddAbove
  have nz : m + 13 ≠ 0 := by omega
  have hr : IsPrimitiveRoot (point (m + 13)) (m + 13) :=
    Complex.isPrimitiveRoot_exp _ nz
  have unit := Complex.norm_eq_one_of_pow_eq_one hr.pow_eq_one nz
  have out : point (m + 13) ∉ E := by
    intro inside
    have le : orderOf (point (m + 13)) ≤ m := bound ⟨_, inside, rfl⟩
    rw [← hr.eq_orderOf] at le
    omega
  exact ⟨E, he, apply_at, m + 13, by omega, hr, unit, out, apply_at _ unit out⟩

/-- The printed marked-parameter clause applies at a twelfth root on all four targets. -/
theorem marked_targets :
    schemes (point 26) (display.circle 0 (point 12)) ∧
    schemes (point 26) (display.circle 7 (point 12)) ∧
    schemes (point 26) (display.circle 8 (point 12)) ∧
    schemes (point 26) (display.circle 10 (point 12)) := by
  have h (j : Target) (hj : j = 0 ∨ j = 7 ∨ j = 8 ∨ j = 10) :=
    printed_compact_full_conforms.1.2.2.2 j hj (point 60) (point 26)
      sixtieth frequency (point 12) marked_parameter.2.1
  exact ⟨h 0 (by decide), h 7 (by decide), h 8 (by decide), h 10 (by decide)⟩

/-- For each marked input, evaluate the parameter and the moved point separately. -/
theorem marked_originals :
    let check (i : Fin 29) :=
      let F := supplied display (.inl i)
      schemes (point 26) (F (point 12)) ∧ inOrbit F (moved F) ∧
        torsionPair (moved F) ∧ schemes (point 26) (moved F)
    check 16 ∧ check 17 ∧ check 25 ∧ check 26 := by
  intro check
  have h (i : Fin 29) (hi : i = 16 ∨ i = 17 ∨ i = 25 ∨ i = 26) : check i := by
    have point_data := moved_point (F := supplied display (.inl i))
      (torsion_data.1 (.inl i) _ marked_parameter.2.1)
    have clauses := printed_compact_full_conforms.2.2.1 (point 60) (point 26)
      sixtieth frequency i hi
    exact ⟨clauses.1 _ marked_parameter.2.1, point_data.1, point_data.2,
      clauses.2 _ point_data.1 point_data.2⟩
  exact ⟨h 16 (by decide), h 17 (by decide), h 25 (by decide), h 26 (by decide)⟩

/-- The roster map sends original presentation 17 to target zero. Compare the two
targets by tracking through this presentation, then evaluate the motion at a unit point. -/
theorem tracked_target :
    ∃ f : Origin → Target, Function.Surjective f ∧
      (∀ i, tracked (supplied display i) (display.circle (f i))) ∧
      tracked (display.circle 0) (display.circle (f (.inl 16))) ∧ f (.inl 16) = 0 ∧
      ∃ (p : Turn) (g : Frame), display.circle (f (.inl 16)) (point 12) =
        view g (supplied display (.inl 16) (turn p (point 12))) := by
  obtain ⟨apart, f, onto, ht⟩ := printed_compact_full_conforms.2.2.2 (point 60) sixtieth
  have ready := shortClean ((readTable sixtieth (candidate_package sixtieth).1).2.1 0)
  have back := (printed_four_ordinal_tracking sixtieth 16 0 (Or.inl ⟨rfl, rfl⟩)).2
  have track := Eighteen.onward ready back (ht (.inl 16))
  obtain ⟨p, hp⟩ := ht (.inl 16)
  obtain ⟨g, hg⟩ := hp (point 12) marked_parameter.1
  exact ⟨f, onto, ht, track, (apart 0 _ track).symm, p, g, hg⟩

end Examples
end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.Numbered
end
