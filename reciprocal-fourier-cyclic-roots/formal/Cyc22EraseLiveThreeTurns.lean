module

public import Cyc22EraseLiveThreeWheels

public section

/- Each leaf has only the field parameter l. The increasing triple
   arguments are decomposed by ordinary coordinate inequalities. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Order
open scoped BigOperators
open Moment

/-- Decision procedure for the rigid row list. -/
local instance decRigid (k : RailRow) : Decidable (Rigid k) := by
  unfold Rigid
  repeat' first | refine @instDecidableOr _ _ ?_ ?_ | infer_instance

/-- Decision procedure for the loose row list. -/
local instance decLoose (k : RailRow) : Decidable (Loose k) := by
  unfold Loose
  repeat' first | refine @instDecidableOr _ _ ?_ ?_ | infer_instance

/-- Decision procedure for compatibility with some column scene. -/
local instance decAny (a : Axis × Axis × Axis × Axis) : Decidable (anyColumn a) := by
  unfold anyColumn
  repeat' first | refine @instDecidableOr _ _ ?_ ?_ | infer_instance

private theorem tail3 : ∀ w : Axis, (3:Axis).val < w.val →
    w=4 ∨ w=5 ∨ w=6 ∨ w=7 ∨ w=8 ∨ w=9 ∨ w=10 := by decide
private theorem tail4 : ∀ w : Axis, (4:Axis).val < w.val →
    w=5 ∨ w=6 ∨ w=7 ∨ w=8 ∨ w=9 ∨ w=10 := by decide
private theorem tail5 : ∀ w : Axis, (5:Axis).val < w.val →
    w=6 ∨ w=7 ∨ w=8 ∨ w=9 ∨ w=10 := by decide
private theorem tail6 : ∀ w : Axis, (6:Axis).val < w.val →
    w=7 ∨ w=8 ∨ w=9 ∨ w=10 := by decide
private theorem tail7 : ∀ w : Axis, (7:Axis).val < w.val →
    w=8 ∨ w=9 ∨ w=10 := by decide
private theorem tail8 : ∀ w : Axis, (8:Axis).val < w.val →
    w=9 ∨ w=10 := by decide
private theorem tail9 : ∀ w : Axis, (9:Axis).val < w.val →
    w=10 := by decide

private theorem fixed23 (w : Axis) (h : (3:Axis).val < w.val) :
    wheel (2,3,w) := by
  rcases tail3 w h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold wheel <;> decide +kernel

private theorem fixed24 (w : Axis) (h : (4:Axis).val < w.val) :
    wheel (2,4,w) := by
  rcases tail4 w h with rfl|rfl|rfl|rfl|rfl|rfl <;> unfold wheel <;> decide +kernel

private theorem fixed25 (w : Axis) (h : (5:Axis).val < w.val) :
    wheel (2,5,w) := by
  rcases tail5 w h with rfl|rfl|rfl|rfl|rfl <;> unfold wheel <;> decide +kernel

private theorem fixed26 (w : Axis) (h : (6:Axis).val < w.val) :
    wheel (2,6,w) := by
  rcases tail6 w h with rfl|rfl|rfl|rfl <;> unfold wheel <;> decide +kernel

private theorem fixed27 (w : Axis) (h : (7:Axis).val < w.val) :
    wheel (2,7,w) := by
  rcases tail7 w h with rfl|rfl|rfl <;> unfold wheel <;> decide +kernel

private theorem fixed28 (w : Axis) (h : (8:Axis).val < w.val) :
    wheel (2,8,w) := by
  rcases tail8 w h with rfl|rfl <;> unfold wheel <;> decide +kernel

private theorem fixed29 (w : Axis) (h : (9:Axis).val < w.val) :
    wheel (2,9,w) := by
  rcases tail9 w h with rfl; unfold wheel; decide +kernel

private theorem fixed34 (w : Axis) (h : (4:Axis).val < w.val) :
    wheel (3,4,w) := by
  rcases tail4 w h with rfl|rfl|rfl|rfl|rfl|rfl <;> unfold wheel <;> decide +kernel

private theorem fixed35 (w : Axis) (h : (5:Axis).val < w.val) :
    wheel (3,5,w) := by
  rcases tail5 w h with rfl|rfl|rfl|rfl|rfl <;> unfold wheel <;> decide +kernel

private theorem fixed36 (w : Axis) (h : (6:Axis).val < w.val) :
    wheel (3,6,w) := by
  rcases tail6 w h with rfl|rfl|rfl|rfl <;> unfold wheel <;> decide +kernel

private theorem fixed37 (w : Axis) (h : (7:Axis).val < w.val) :
    wheel (3,7,w) := by
  rcases tail7 w h with rfl|rfl|rfl <;> unfold wheel <;> decide +kernel

private theorem fixed38 (w : Axis) (h : (8:Axis).val < w.val) :
    wheel (3,8,w) := by
  rcases tail8 w h with rfl|rfl <;> unfold wheel <;> decide +kernel

private theorem fixed39 (w : Axis) (h : (9:Axis).val < w.val) :
    wheel (3,9,w) := by
  rcases tail9 w h with rfl; unfold wheel; decide +kernel

private theorem fixed45 (w : Axis) (h : (5:Axis).val < w.val) :
    wheel (4,5,w) := by
  rcases tail5 w h with rfl|rfl|rfl|rfl|rfl <;> unfold wheel <;> decide +kernel

private theorem fixed46 (w : Axis) (h : (6:Axis).val < w.val) :
    wheel (4,6,w) := by
  rcases tail6 w h with rfl|rfl|rfl|rfl <;> unfold wheel <;> decide +kernel

private theorem fixed47 (w : Axis) (h : (7:Axis).val < w.val) :
    wheel (4,7,w) := by
  rcases tail7 w h with rfl|rfl|rfl <;> unfold wheel <;> decide +kernel

private theorem fixed48 (w : Axis) (h : (8:Axis).val < w.val) :
    wheel (4,8,w) := by
  rcases tail8 w h with rfl|rfl <;> unfold wheel <;> decide +kernel

private theorem fixed49 (w : Axis) (h : (9:Axis).val < w.val) :
    wheel (4,9,w) := by
  rcases tail9 w h with rfl; unfold wheel; decide +kernel

private theorem fixed56 (w : Axis) (h : (6:Axis).val < w.val) :
    wheel (5,6,w) := by
  rcases tail6 w h with rfl|rfl|rfl|rfl <;> unfold wheel <;> decide +kernel

private theorem fixed57 (w : Axis) (h : (7:Axis).val < w.val) :
    wheel (5,7,w) := by
  rcases tail7 w h with rfl|rfl|rfl <;> unfold wheel <;> decide +kernel

private theorem fixed58 (w : Axis) (h : (8:Axis).val < w.val) :
    wheel (5,8,w) := by
  rcases tail8 w h with rfl|rfl <;> unfold wheel <;> decide +kernel

private theorem fixed59 (w : Axis) (h : (9:Axis).val < w.val) :
    wheel (5,9,w) := by
  rcases tail9 w h with rfl; unfold wheel; decide +kernel

private theorem fixed67 (w : Axis) (h : (7:Axis).val < w.val) :
    wheel (6,7,w) := by
  rcases tail7 w h with rfl|rfl|rfl <;> unfold wheel <;> decide +kernel

private theorem fixed68 (w : Axis) (h : (8:Axis).val < w.val) :
    wheel (6,8,w) := by
  rcases tail8 w h with rfl|rfl <;> unfold wheel <;> decide +kernel

private theorem fixed69 (w : Axis) (h : (9:Axis).val < w.val) :
    wheel (6,9,w) := by
  rcases tail9 w h with rfl; unfold wheel; decide +kernel

private theorem fixed78 (w : Axis) (h : (8:Axis).val < w.val) :
    wheel (7,8,w) := by
  rcases tail8 w h with rfl|rfl <;> unfold wheel <;> decide +kernel

private theorem fixed79 (w : Axis) (h : (9:Axis).val < w.val) :
    wheel (7,9,w) := by
  rcases tail9 w h with rfl; unfold wheel; decide +kernel

private theorem fixed89 (w : Axis) (h : (9:Axis).val < w.val) :
    wheel (8,9,w) := by
  rcases tail9 w h with rfl; unfold wheel; decide +kernel

private theorem after2 (v w : Axis) (h : (2:Axis).val < v.val)
    (k : v.val < w.val) (t : v.val < 10) : wheel (2,v,w) := by
  have slot : ∀ y : Axis, (2:Axis).val < y.val → y.val < 10 →
      y=3 ∨ y=4 ∨ y=5 ∨ y=6 ∨ y=7 ∨ y=8 ∨ y=9 := by decide
  rcases slot v h t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fixed23 w k
  · exact fixed24 w k
  · exact fixed25 w k
  · exact fixed26 w k
  · exact fixed27 w k
  · exact fixed28 w k
  · exact fixed29 w k

private theorem after3 (v w : Axis) (h : (3:Axis).val < v.val)
    (k : v.val < w.val) (t : v.val < 10) : wheel (3,v,w) := by
  have slot : ∀ y : Axis, (3:Axis).val < y.val → y.val < 10 →
      y=4 ∨ y=5 ∨ y=6 ∨ y=7 ∨ y=8 ∨ y=9 := by decide
  rcases slot v h t with rfl|rfl|rfl|rfl|rfl|rfl
  · exact fixed34 w k
  · exact fixed35 w k
  · exact fixed36 w k
  · exact fixed37 w k
  · exact fixed38 w k
  · exact fixed39 w k

private theorem after4 (v w : Axis) (h : (4:Axis).val < v.val)
    (k : v.val < w.val) (t : v.val < 10) : wheel (4,v,w) := by
  have slot : ∀ y : Axis, (4:Axis).val < y.val → y.val < 10 →
      y=5 ∨ y=6 ∨ y=7 ∨ y=8 ∨ y=9 := by decide
  rcases slot v h t with rfl|rfl|rfl|rfl|rfl
  · exact fixed45 w k
  · exact fixed46 w k
  · exact fixed47 w k
  · exact fixed48 w k
  · exact fixed49 w k

private theorem after5 (v w : Axis) (h : (5:Axis).val < v.val)
    (k : v.val < w.val) (t : v.val < 10) : wheel (5,v,w) := by
  have slot : ∀ y : Axis, (5:Axis).val < y.val → y.val < 10 →
      y=6 ∨ y=7 ∨ y=8 ∨ y=9 := by decide
  rcases slot v h t with rfl|rfl|rfl|rfl
  · exact fixed56 w k
  · exact fixed57 w k
  · exact fixed58 w k
  · exact fixed59 w k

private theorem after6 (v w : Axis) (h : (6:Axis).val < v.val)
    (k : v.val < w.val) (t : v.val < 10) : wheel (6,v,w) := by
  have slot : ∀ y : Axis, (6:Axis).val < y.val → y.val < 10 →
      y=7 ∨ y=8 ∨ y=9 := by decide
  rcases slot v h t with rfl|rfl|rfl
  · exact fixed67 w k
  · exact fixed68 w k
  · exact fixed69 w k

private theorem after7 (v w : Axis) (h : (7:Axis).val < v.val)
    (k : v.val < w.val) (t : v.val < 10) : wheel (7,v,w) := by
  have slot : ∀ y : Axis, (7:Axis).val < y.val → y.val < 10 →
      y=8 ∨ y=9 := by decide
  rcases slot v h t with rfl|rfl
  · exact fixed78 w k
  · exact fixed79 w k

private theorem after8 (v w : Axis) (h : (8:Axis).val < v.val)
    (k : v.val < w.val) (t : v.val < 10) : wheel (8,v,w) := by
  have slot : ∀ y : Axis, (8:Axis).val < y.val → y.val < 10 →
      y=9 := by decide
  rcases slot v h t with rfl
  · exact fixed89 w k

theorem turns {b : Triad} (ord : Rise b) (off : b.1 ∉ Triple.pair P) : wheel b := by
  obtain ⟨u,v,w⟩ := b
  change u.val < v.val ∧ v.val < w.val at ord
  have k : ∀ a : Axis, a.val < 11 := by decide
  have z := k w
  have d : v.val < 10 := lt_of_lt_of_le ord.2 (Nat.le_of_lt_succ z)
  have a : u.val < 9 := lt_of_lt_of_le ord.1 (Nat.le_of_lt_succ d)
  have slot : ∀ x : Axis, x ∉ Triple.pair P → x.val < 9 →
      x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 := by decide
  rcases slot u off a with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact after2 v w ord.1 ord.2 d
  · exact after3 v w ord.1 ord.2 d
  · exact after4 v w ord.1 ord.2 d
  · exact after5 v w ord.1 ord.2 d
  · exact after6 v w ord.1 ord.2 d
  · exact after7 v w ord.1 ord.2 d
  · exact after8 v w ord.1 ord.2 d

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Order
end
