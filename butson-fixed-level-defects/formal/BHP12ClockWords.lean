module

public import BHP12ExceptionalIsolation

public section

/- Actual shared words on the two retained copies. K below is their
   zero-shift projection, not an asserted independent product of slots. -/
namespace Butson.DirectionLaw.Exceptional.Words
open Butson.DirectionLaw.Exceptional.Clock
open Butson.DirectionLaw.Exceptional.Isolation

/-- Nonzero residue modulo five used as the inverse of the twisting unit. -/
abbrev Letter := {w : F // w ≠ 0}

/-- Compose mode transformations with the exceptional fibre shifted to zero. -/
@[expose] def run : List Letter → Slot → Slot
  | [] => id
  | w :: ws => fun x => act pi0 w.val (run ws x)

private theorem chain (xs ys : List Letter) (x : Slot) :
    run (xs ++ ys) x = run xs (run ys x) := by
  induction xs with
  | nil => rfl
  | cons w ws ih => exact congrArg (act pi0 w.val) ih

/-- A single word realizes the prescribed displacement and maps on both retained copies. -/
@[expose] def Word (s : F) (x : Box) : Prop :=
  ∃ xs : List Letter, ∀ j h d : F, h ≠ 0 →
    run xs (place 2 j h d) = place 2 (j-s) h ((x j).1 d) ∧
    run xs (place 3 j h d) = place 3 (j-s) h ((x j).2 d)

/-- Local maps realized by a word of zero total displacement. -/
@[expose] def K (x : Box) : Prop := Word 0 x

/- t is the displacement of the right-hand factor, which acts first. -/
/-- Compose the maps in each copy after translating the first map's input site. -/
@[expose] def cross (t : F) (x y : Box) : Box := fun i =>
  (fun d => (x (i-t)).1 ((y i).1 d), fun d => (x (i-t)).2 ((y i).2 d))

theorem box_ext {x y : Box}
    (h : ∀ i d : F, (x i).1 d = (y i).1 d ∧ (x i).2 d = (y i).2 d) : x = y := by
  funext i
  exact Prod.ext (funext fun d => (h i d).1) (funext fun d => (h i d).2)

theorem join {s t : F} {x y : Box} (hx : Word s x) (hy : Word t y) :
    Word (t+s) (cross t x y) := by
  obtain ⟨xs,px⟩ := hx
  obtain ⟨ys,py⟩ := hy
  have disp : ∀ a b c : F, a-b-c = a-(b+c) := by decide
  refine ⟨xs ++ ys, ?_⟩
  intro j h d hh
  constructor
  · rw [chain, (py j h d hh).1, (px _ h _ hh).1, disp]; rfl
  · rw [chain, (py j h d hh).2, (px _ h _ hh).2, disp]; rfl

theorem closed {x y : Box} (hx : K x) (hy : K y) : K (mul x y) := by
  have z : ∀ i : F, i-0 = i := by decide
  have eq : cross 0 x y = mul x y := by
    funext i
    simp only [cross, mul, z]
  rw [← eq]
  exact join (s := 0) (t := 0) (x := x) (y := y) hx hy

/-- Local frequency update at departure from or arrival at the exceptional fibre. -/
@[expose] def face (a w j d : F) : F :=
  if j = 0 then depart a w d else if j = w then E a w d else d

/-- Both retained local frequency updates for a single inverse-unit letter. -/
@[expose] def frame (w : F) : Box := fun j => (face 2 w j, face 3 w j)

theorem single (a w j h d : F) (hw : w ≠ 0) (hh : h ≠ 0) :
    act pi0 w (place a j h d) = place a (j-w) h (face a w j d) := by
  by_cases e : j = 0
  · subst j
    exact departure a w h d hw hh
  by_cases f : j = w
  · subst j
    have zero : ∀ x : F, x-x = 0 := by decide
    rw [arrival a w h d hw hh, zero]
    simp only [face, ite_eq_right hw, ite_true]
  have sub : ∀ x y : F, x ≠ y → x-y ≠ 0 := by decide
  rw [ordinary a j w h d hw hh e (sub _ _ f)]
  simp only [face, ite_eq_right e, ite_eq_right f]

theorem letter (w : F) (hw : w ≠ 0) : Word w (frame w) := by
  refine ⟨[⟨w,hw⟩], ?_⟩
  intro j h d hh
  exact ⟨single 2 w j h d hw hh, single 3 w j h d hw hh⟩

/-- Local maps for the unit displacement on the two retained copies. -/
@[expose] def tBox : Box := fun j => (fun d => if j = 0 then Clock.row 2 1 4 3 d else d, fun d => d)
/-- Local maps for the inverse unit displacement. -/
@[expose] def tRev : Box := fun j => (fun d => if j = 4 then Clock.row 2 1 4 3 d else d, fun d => d)

/-- Local maps for displacement two, with exceptional source sites zero and two. -/
@[expose] def uBox : Box := fun j =>
  (fun d => if j = 0 then Clock.row 3 2 4 1 d else if j = 2 then Clock.row 1 3 4 2 d else d,
   fun d => if j = 0 then Clock.row 4 3 2 1 d else if j = 2 then Clock.row 4 3 2 1 d else d)

/-- Local maps inverse to the displacement-two letter, with displacement three. -/
@[expose] def uRev : Box := fun j =>
  (fun d => if j = 0 then Clock.row 1 4 2 3 d else if j = 3 then Clock.row 4 2 1 3 d else d,
   fun d => if j = 0 then Clock.row 4 3 2 1 d else if j = 3 then Clock.row 4 3 2 1 d else d)

private theorem same (p : Prop) [Decidable p] (d : F) :
    (if p then d else d) = d := by
  by_cases hp : p
  · rw [ite_eq_left hp]
  · rw [ite_eq_right hp]

theorem wordT : Word 1 tBox := by
  have eq : frame 1 = tBox := by
    apply box_ext
    intro i d
    have a (d : F) := (at_one d).1
    have b (d : F) := (at_one d).2.1
    have c (d : F) := (at_one d).2.2.1
    have e₃ (d : F) := (at_one d).2.2.2
    constructor <;> simp only [frame, face, tBox, a, b, c, e₃, same]
  rw [← eq]
  exact letter 1 (by decide)

theorem wordR : Word 4 tRev := by
  have eq : frame 4 = tRev := by
    apply box_ext
    intro i d
    have a (d : F) := (at_neg_one d).1
    have b (d : F) := (at_neg_one d).2.1
    have c (d : F) := (at_neg_one d).2.2.1
    have e₃ (d : F) := (at_neg_one d).2.2.2
    by_cases e : i = 0
    · subst i
      constructor <;> simp only [frame, face, tRev, a, b, c, e₃, same]; rfl
    · constructor <;> simp only [frame, face, tRev, a, b, c, e₃, ite_eq_right e, same]
  rw [← eq]
  exact letter 4 (by decide)

theorem wordU : Word 2 uBox := by
  have eq : frame 2 = uBox := by
    apply box_ext
    intro i d
    have a (d : F) := (at_two d).1
    have b (d : F) := (at_two d).2.1
    have c (d : F) := (at_two d).2.2.1
    have e₃ (d : F) := (at_two d).2.2.2
    constructor <;> simp only [frame, face, uBox, a, b, c, e₃]
  rw [← eq]
  exact letter 2 (by decide)

theorem wordV : Word 3 uRev := by
  have eq : frame 3 = uRev := by
    apply box_ext
    intro i d
    have a (d : F) := (at_neg_two d).1
    have b (d : F) := (at_neg_two d).2.1
    have c (d : F) := (at_neg_two d).2.2.1
    have e₃ (d : F) := (at_neg_two d).2.2.2
    constructor <;> simp only [frame, face, uRev, a, b, c, e₃]
  rw [← eq]
  exact letter 3 (by decide)

/- These identities check both inverse conventions on the retained copies. -/

theorem return_five : K stock := by
  have t2 := join wordT wordT
  rw [show (1 : F) + 1 = 2 by decide] at t2
  have t4 := join t2 t2
  rw [show (2 : F) + 2 = 4 by decide] at t4
  have eq : cross 4 tBox (cross 2 (cross 1 tBox tBox) (cross 1 tBox tBox)) = stock := by
    apply box_ext
    decide
  have finish := join wordT t4
  rw [eq, show (4 : F) + 1 = 0 by decide] at finish
  exact finish

end Butson.DirectionLaw.Exceptional.Words
