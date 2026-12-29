module

public import Order25WalkPull

/-! Express the increments of directions along consecutive fibres of the shift. -/

public section

noncomputable section
namespace Order25.RowIncidence.Geometry.Loop
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact
open CountAct
open Walk (translate slide)
open Cycles (v)
open LegendrePairs.Order25.Lines.Orbit (clock stable_iff)
open scoped Classical

/-- The action adding one to both the row and the fibre coordinate. -/
abbrev pair := (Walk.step,translation 1)
/-- Translate the row label by c, with inverse given by subtracting c. -/
@[expose]
def move (c : F) : Equiv.Perm F where
  toFun s := s+c
  invFun s := s-c
  left_inv s := add_sub_cancel_right s c
  right_inv s := sub_add_cancel s c

/-- Translate the argument of a direction by i and normalize the resulting permutation. -/
def tilt (i : F) (l : Line) := Cross.image (move i) l
/-- Give fibre k the direction obtained by translating the argument by −k and normalizing. -/
def path (l : Line) (k : F) := tilt (-k) l

theorem tilt_add (i j : F) (l : Line) : tilt i (tilt j l) = tilt (i+j) l := by
  change Cross.image (move i) (normal ((move j).trans l.val)) =
    normal ((move (i+j)).trans l.val)
  rw [Cross.image_normal]
  apply congrArg normal
  apply Equiv.ext
  intro s
  change l.val (s+i+j) = l.val (s+(i+j))
  rw [add_assoc]

theorem tilt_zero (l : Line) : tilt 0 l = l := by
  have e : (move 0).trans l.val = l.val := by
    apply Equiv.ext
    intro s
    change l.val (s+0) = l.val s
    rw [add_zero]
  exact (congrArg normal e).trans (normal_line _)

theorem start_at (l : Line) : path l 0 = l := by rw [path,neg_zero,tilt_zero]

theorem forward (l : Line) (k : F) : tilt 1 (path l (k+1)) = path l k := by
  unfold path
  rw [tilt_add,show 1 + -(k+1) = -k by ring]

theorem returning (l : Line) (k : F) : tilt k (path l k) = l := by
  unfold path
  rw [tilt_add,add_neg_cancel,tilt_zero]

theorem locked (L : Labels) :
    LegendrePairs.Order25.Lines.Orbit.Stable pair L ↔ ∀ k, tilt 1 (L (k+1)) = L k := by
  rw [stable_iff]
  unfold pair
  simp only [clock_add]; rfl

/-- Fibre zero determines every direction assignment stable under simultaneous unit shifts. -/
@[expose]
def catalog : Line ≃ Chosen pair where
  toFun l := ⟨path l,(locked _).mpr (forward l)⟩
  invFun L := L.val 0
  left_inv l := start_at l
  right_inv L := by
    apply Subtype.ext
    funext k
    refine Walk.around (fun t => path (L.val 0) t = L.val t) (start_at _) ?_ k
    intro t h
    have h₁ := (forward (L.val 0) t).trans (h.trans (((locked _).mp L.property) t).symm)
    have h₂ := congrArg (tilt (-1)) h₁
    simpa only [tilt_add,neg_add_cancel,tilt_zero] using h₂

/-- The increment from i to i + 1 used to normalize the translated direction. -/
def scale (i : F) (l : Line) : F := l.val (1+i) - l.val i

theorem tilted (i : F) (l : Line) : translate i (v l) = scale i l • v (tilt i l) := by
  apply Subtype.ext
  funext s
  have h := dir_ray (fun _ => (move i).trans l.val) 0 s
  change l.val (s+i) - l.val (0+i) =
    (l.val (1+i)-l.val (0+i)) * (tilt i l).val s at h
  rw [zero_add] at h
  exact h

theorem forward_v (l : Line) (k : F) :
    slide (v (path l (k+1))) = scale 1 (path l (k+1)) • v (path l k) := by
  rw [slide,tilted,forward]

end Order25.RowIncidence.Geometry.Loop
