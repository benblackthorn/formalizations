module

public import Cyc22L198ReturnLines

public section

namespace RF.CyclicRootRoles.At22.Literal
open scoped BigOperators Classical
open Cyc22.LengthInterface (Lines Live roster)
open Cyc22.LengthInterface.Erasure.Moving.Patch
  (Choice coord varAt intoAfter radial)
open RF.CyclicRootRoles.At22.FixChart
  (Old old_surj old_zero oldImage residue stretch shrink left speed alpha beta
   map_radial map_time map_first)
open RF.CyclicRootRoles.At22.Overlap (ev rec_value)
noncomputable section
attribute [local irreducible] roster labels
variable {H : Weight} {i l : G} {m : Mark} {z : Pair}
variable {k : ↥(roster zeta)} {h w : Vec}

/- The roster index is used only to type Choice. It is arbitrary
   and is not used as the eventual support of the tested point. -/
/-- Normalized patch using the constant unit vector and its reflected transform. -/
def unitChart (k : ↥(roster zeta)) (H : Weight) (bal : balanced H) (i l : G) :
    Choice zeta k (fun _ => 1) (R (fun _ => 1)) where
  L := i
  I := l
  μ := fun x => -H (.inl x)
  ν := fun y => -H (.inr y)
  nzX := by
    rw [← F_read, FR]
    exact one_ne_zero
  nzD := one_ne_zero
  balanced := by
    rw [balanced,Fintype.sum_sum_type] at bal
    rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib, add_comm, ← neg_add_rev, bal, neg_zero]

theorem unit_speed (k : ↥(roster zeta)) (H : Weight) (bal : balanced H) (i l : G) :
    speed (unitChart k H bal i l) = H := by
  funext m
  rcases m with a | b
  · exact neg_neg (H (.inl a))
  exact neg_neg (H (.inr b))

theorem at_time (k : ↥(roster zeta)) (bal : balanced H)
    (point : atBoundary H i (.inl l) z) :
    ∃ r ∈ labels, reads z r := by
  let c := unitChart k H bal i l
  have chart : atBoundary (speed c) c.L (.inl c.I) z := by
    rw [show speed c = H from unit_speed k H bal i l]
    exact point
  have x : alpha c = 1 := by
    change Cyc22.LengthInterface.wave zeta (R (fun _ => 1)) i = 1
    rw [← F_read, FR]
  exact classify_unit c chart x rfl

theorem left_pivot (point : atBoundary H i m z) : ∃ l : G, z.2 (.inl l) ≠ 0 := by
  by_contra absent
  have no : leftPart z.2 = 0 := by
    funext l
    by_contra nz
    exact absent ⟨l,nz⟩
  have rel := determined (dependent point)
  rw [no,covector_zero] at rel
  exact one_ne_zero (point.2.1.symm.trans (congrFun rel m))

theorem erase_scale {b : ℂ} (hb : b ≠ 0) {r : Mask}
    (t : reads (Overlap.repaint z b) r) : reads z r := by
  refine ⟨t.1,?_⟩
  intro j
  have a := t.2 j
  change b * z.2 j ≠ 0 ↔ _ at a
  exact ⟨fun ne => a.mp (mul_ne_zero hb ne), fun hit e => a.mpr hit (by rw [e,mul_zero])⟩

theorem every_point (k : ↥(roster zeta)) (bal : balanced H)
    (i : G) (m : Mark) (z : Pair) (point : atBoundary H i m z) :
    ∃ r ∈ labels, reads z r := by
  obtain ⟨l,hl⟩ := left_pivot point
  have hit := Overlap.forward (n := .inl l) point (inv_mul_cancel₀ hl)
  obtain ⟨r,hr,rd⟩ := at_time k bal hit
  exact ⟨r,hr,erase_scale (inv_ne_zero hl) rd⟩

theorem all_special (k : ↥(roster zeta)) (tr : Cyc22.LengthInterface.Transversality zeta)
    (good : charged H) : labelledSpecial H :=
  (remaining_iff tr good).mpr (every_point k good.1)

end
end RF.CyclicRootRoles.At22.Literal
