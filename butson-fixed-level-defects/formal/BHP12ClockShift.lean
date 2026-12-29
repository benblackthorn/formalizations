module

public import BHP12ClockImage
public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker

public section

/- Every clock record is invertible: undo a single step at its two
   exceptional positions, then reverse a word. No ambient group order. -/
noncomputable section
namespace Butson.DirectionLaw.Exceptional.Words.Sync

open Butson.DirectionLaw.Exceptional.Clock
open Butson.DirectionLaw.Exceptional.Isolation

theorem compose_assoc (x y z : G) : (x * y) * z = x * (y * z) := by
  refine same (add_assoc z.travel y.travel x.travel).symm ?_
  change cross z.travel (cross y.travel x.body y.body) z.body =
    cross (z.travel + y.travel) x.body (cross z.travel y.body z.body)
  apply box_ext
  intro i d
  simp only [cross, sub_add_eq_sub_sub, true_and]

theorem identity_left (x : G) : 1 * x = x :=
  same (add_zero x.travel) (box_ext fun _ _ => ⟨rfl, rfl⟩)

open Butson.DirectionLaw.Exceptional.Clock renaming nneg → minus_live

private theorem undo (a w j d : F) (hw : w ≠ 0) :
    face a (Clock.neg w) (j - w) (face a w j d) = d := by
  have hn := minus_live w hw
  by_cases h0 : j = 0
  · subst j
    change face a (Clock.neg w) (Clock.neg w) (face a w 0 d) = d
    simpa only [face, ite_eq_right hn, ite_true] using (inverse_labels a w d hw).1
  by_cases hwj : j = w
  · subst j
    have h := (inverse_labels a (Clock.neg w) d hn).2
    rw [(by decide : ∀ t : F, Clock.neg (Clock.neg t) = t) w] at h
    simpa only [sub_self, face, ite_eq_right hw, ite_true] using h
  · have h1 : j - w ≠ 0 := sub_ne_zero.mpr hwj
    have h2 : j - w ≠ Clock.neg w := by
      intro e
      change j - w = 0 - w at e
      exact h0 (sub_left_inj.mp e)
    simp only [face, ite_eq_right h0, ite_eq_right hwj, ite_eq_right h1, ite_eq_right h2]

/-- Step corresponding to the opposite nonzero residue of a letter. -/
private def back (w : Letter) : G :=
  step ⟨Clock.neg w.val, minus_live w.val w.property⟩

private theorem undo_step (w : Letter) : back w * step w = 1 := by
  refine same ?_ ?_
  · exact (by decide : ∀ t : F, t + Clock.neg t = 0) w.val
  · apply box_ext
    intro j d
    exact ⟨undo 2 w.val j d w.property, undo 3 w.val j d w.property⟩

private theorem reverse_word (xs : List Letter) : ∃ y : G, y * record xs = 1 := by
  induction xs with
  | nil => exact ⟨1, identity_left 1⟩
  | cons w ws ih =>
    obtain ⟨y, h⟩ := ih
    refine ⟨y * back w, ?_⟩
    rw [record_cons, compose_assoc y (back w), ← compose_assoc (back w) (step w),
      undo_step, identity_left]
    exact h

theorem left_inverse (x : G) : ∃ y : G, y * x = 1 := by
  obtain ⟨xs, rfl⟩ := record_onto x
  exact reverse_word xs

/-- Inverse record obtained from a left inverse for composition. -/
instance instInvClock : Inv G := ⟨fun x => Classical.choose (left_inverse x)⟩
/-- Group structure on the synchronized records using composition of their actions. -/
instance instGroupClock : Group G := Group.ofLeftAxioms compose_assoc identity_left
  (fun x => Classical.choose_spec (left_inverse x))

/-- Homomorphism recording the total displacement as a cyclic group element. -/
def shift : G →* Multiplicative F where
  toFun g := Multiplicative.ofAdd g.travel
  map_one' := rfl
  map_mul' x y := congrArg (fun s : F => Multiplicative.ofAdd s) (add_comm y.travel x.travel)

/-- Record of a unit step, decreasing the source clock index by one. -/
def advance : G := ⟨1, tBox, wordT⟩

theorem shift_T : shift advance = Multiplicative.ofAdd (1 : F) := by rfl

theorem onto : Function.Surjective shift := by
  intro q
  refine ⟨advance ^ q.toAdd.val, ?_⟩
  rw [map_pow, shift_T]
  have h : ∀ t : F, (Multiplicative.ofAdd (1 : F)) ^ t.val = Multiplicative.ofAdd t := by decide
  exact h q.toAdd

theorem in_kernel (x : G) : x ∈ shift.ker ↔ x.travel = 0 := by
  rw [MonoidHom.mem_ker]
  rfl

end Butson.DirectionLaw.Exceptional.Words.Sync
