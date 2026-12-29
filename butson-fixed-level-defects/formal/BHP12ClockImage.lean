module

public import BHP12ClockWords
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Group.Basic

public section

/- The image seen on the two retained synchronized clock families.
   No appeal to an identification with the full physical permutations. -/
namespace Butson.DirectionLaw.Exceptional.Words.Sync

open Butson.DirectionLaw.Exceptional.Clock
open Butson.DirectionLaw.Exceptional.Isolation

/-- Synchronized record of a word's displacement and its two local actions at every site. -/
structure G where
  /-- Amount by which the word decreases the clock index. -/
  travel : F
  /-- Pair of local frequency maps at each source site. -/
  body : Box
  /-- A common generator word realizes both local maps and the displacement. -/
  valid : Word travel body

theorem same {x y : G} (hs : x.travel = y.travel) (hb : x.body = y.body) : x = y := by
  rcases x with ⟨s, b, h⟩
  rcases y with ⟨t, c, k⟩
  change s = t at hs
  change b = c at hb
  subst t
  subst c
  rfl

theorem empty_word : Word 0 Isolation.one := by
  refine ⟨[], ?_⟩
  intro j h d hh
  rw [sub_zero]
  exact ⟨rfl, rfl⟩

/-- The empty word gives the neutral record with identity local maps. -/
instance : One G := ⟨⟨0, Isolation.one, empty_word⟩⟩
/-- Compose records by shifting the first local maps by the second displacement. -/
instance : Mul G := ⟨fun x y =>
  ⟨y.travel + x.travel, cross y.travel x.body y.body, join x.valid y.valid⟩⟩

/-- Record of the single letter with the indicated inverse-unit label. -/
@[expose] def step (w : Letter) : G := ⟨w.val, frame w.val, letter w.val w.property⟩

/-- Multiply the records of a word in order, starting from the identity for an empty word. -/
@[expose] def record : List Letter → G
  | [] => 1
  | w :: ws => step w * record ws

theorem record_nil : record [] = 1 := rfl
theorem record_cons (w : Letter) (ws : List Letter) :
    record (w :: ws) = step w * record ws := rfl

/-- The recorded travel and two local permutations reproduce the word on both moving branches. -/
private def Tracks (xs : List Letter) (g : G) : Prop :=
  ∀ j h d : F, h ≠ 0 →
    run xs (place 2 j h d) = place 2 (j - g.travel) h ((g.body j).1 d) ∧
    run xs (place 3 j h d) = place 3 (j - g.travel) h ((g.body j).2 d)

private theorem tracks_record (xs : List Letter) : Tracks xs (record xs) := by
  induction xs with
  | nil =>
    intro j h d hh
    change place 2 j h d = place 2 (j - 0) h d ∧ place 3 j h d = place 3 (j - 0) h d
    rw [sub_zero]
    exact ⟨rfl, rfl⟩
  | cons w ws ih =>
    intro j h d hh
    obtain ⟨a, b⟩ := ih j h d hh
    constructor
    · change act pi0 w.val (run ws (place 2 j h d)) =
        place 2 (j - ((record ws).travel + w.val)) h
          (face 2 w.val (j - (record ws).travel) (((record ws).body j).1 d))
      rw [a, single 2 w.val _ h _ w.property hh, sub_add_eq_sub_sub]
    · change act pi0 w.val (run ws (place 3 j h d)) =
        place 3 (j - ((record ws).travel + w.val)) h
          (face 3 w.val (j - (record ws).travel) (((record ws).body j).2 d))
      rw [b, single 3 w.val _ h _ w.property hh, sub_add_eq_sub_sub]

theorem observed (xs : List Letter) (j h d : F) (hh : h ≠ 0) :
    run xs (place 2 j h d) = place 2 (j - (record xs).travel) h (((record xs).body j).1 d) ∧
    run xs (place 3 j h d) = place 3 (j - (record xs).travel) h (((record xs).body j).2 d) :=
  tracks_record xs j h d hh

private theorem separate {a i j d e : F} (h : place a i 1 d = place a j 1 e) :
    i = j ∧ d = e := by
  have h1 := congrArg (fun z : Slot => z.2.1) h
  change i * 1 = j * 1 at h1
  have u : ∀ k : F, k * 1 = k := by decide
  rw [u i, u j] at h1
  subst j
  refine ⟨rfl, ?_⟩
  have h2 := congrArg (fun z : Slot => z.2.2.2) h
  change (if i = 0 then C a 1 d else d) = (if i = 0 then C a 1 e else e) at h2
  by_cases h0 : i = 0
  · simp only [ite_eq_left h0] at h2
    have back := congrArg (fun v => E a (Clock.neg 1) (Ci a (Clock.neg 1) v)) h2
    change E a (Clock.neg 1) (depart a 1 d) = E a (Clock.neg 1) (depart a 1 e) at back
    rw [(inverse_labels a 1 d (by decide)).1, (inverse_labels a 1 e (by decide)).1] at back
    exact back
  · simp only [ite_eq_right h0] at h2
    exact h2

private theorem identify {xs : List Letter} {g : G} (t : Tracks xs g) : record xs = g := by
  have a (j d : F) := separate
    ((observed xs j 1 d (by decide)).1.symm.trans (t j 1 d (by decide)).1)
  have b (j d : F) := separate
    ((observed xs j 1 d (by decide)).2.symm.trans (t j 1 d (by decide)).2)
  exact same (sub_right_inj.mp (a 0 0).1)
    (box_ext fun i d => ⟨(a i d).2, (b i d).2⟩)

theorem record_onto : Function.Surjective record := by
  intro g
  obtain ⟨xs, h⟩ := g.valid
  exact ⟨xs, identify (xs := xs) (g := g) h⟩

theorem of_run_eq {xs ys : List Letter} (h : run xs = run ys) : record xs = record ys := by
  apply identify
  intro j k d hk
  rw [h]
  exact observed ys j k d hk

end Butson.DirectionLaw.Exceptional.Words.Sync
