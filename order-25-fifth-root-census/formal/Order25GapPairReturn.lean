module

public import Order25GapPairRoll
import Mathlib.Algebra.Field.ZMod

public section

/- Five actual legs suffice to reach the exception and compare the
   two outgoing differences. The raw return need not be the identity. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Reset
open LegendrePairs.Order25.Lines (tone_zero)
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- Read a mixed mode after n steps from row a of the exceptional fibre. -/
def visit (x : Modes) (p : NZ) (a : F) (d : NZ) (n : F) : ℂ :=
  let s := a+n*d.val
  let k := 4+n*p.val
  mixedRead x s k p (launch s k d)

theorem visit_zero (x : Modes) (p : NZ) (a : F) (d : NZ) :
    visit x p a d 0 = mixedRead x a 4 p (launch a 4 d) := by
  simp [visit]

variable {x : Modes} (h : Edges false 1 x)
include h

theorem arrow (s k : F) (p d : NZ) :
    mixedRead x s k p (launch s k d) =
      mixedRead x (s+d.val) (k+p.val) p (launch s (k+p.val) d) := by
  have e := h (s,k) (s+d.val,k+p.val)
  simp only [outFreq,inFreq,one_mul,show k+p.val-k=p.val by ring,
    show tilt false=0 by rfl,mul_zero,zero_mul,neg_zero,tone_zero] at e
  exact e

theorem advance (p : NZ) (a : F) (d : NZ) (n m : F)
    (succEq : n+1=m) (nz : m ≠ 0) : visit x p a d n = visit x p a d m := by
  have s : a+n*d.val+d.val = a+m*d.val := by rw [← succEq]; ring
  have k : 4+n*p.val+p.val = 4+m*p.val := by rw [← succEq]; ring
  have plain : 4+m*p.val ≠ 4 := by
    intro bad
    have z : m*p.val=0 := add_left_cancel (show (4:F)+m*p.val = 4+0 by
      rw [add_zero]; exact bad)
    exact mul_ne_zero nz p.property z
  simp only [visit]
  rw [arrow h (a+n*d.val) (4+n*p.val) p d,s,k,
    plain_launch (a+n*d.val) _ d plain,plain_launch (a+m*d.val) _ d plain]

theorem same_block (p : NZ) (a : F) (d : NZ) (n : F) :
    visit x p a d 0 = visit x p a d n := by
  have u := advance h p a d 0 1 (by decide) (by decide)
  have v := u.trans (advance h p a d 1 2 (by decide) (by decide))
  have w := v.trans (advance h p a d 2 3 (by decide) (by decide))
  have z := w.trans (advance h p a d 3 4 (by decide) (by decide))
  rcases (show ∀ t : F, t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 by decide) n with
    e|e|e|e|e
  · rw [e]
  · rw [e]; exact u
  · rw [e]; exact v
  · rw [e]; exact w
  · rw [e]; exact z

theorem return_value (p : NZ) (a : F) (d : NZ) :
    visit x p a d 0 = visit x p a (again a d) 0 := by
  refine (same_block h p a d 4).trans ?_
  have e := arrow h (a-d.val) (4-p.val) p d
  rw [sub_add_cancel,sub_add_cancel] at e
  have end_s : a+4*d.val=a-d.val := by rw [show (4:F) = -1 by decide]; ring
  have end_k : 4+4*p.val=4-p.val := by
    rw [show (4:F)*p.val = -p.val by rw [show (4:F) = -1 by decide,neg_one_mul]]
    ring
  rw [visit_zero x p a (again a d)]
  change mixedRead x (a+4*d.val) (4+4*p.val) p (launch (a+4*d.val) (4+4*p.val) d) = _
  rw [end_s,end_k]
  unfold again
  rw [launch_jump]
  exact e

theorem lane_value (p : NZ) (a : F) (d : NZ) :
    visit x p a d 0 = extraRead x (p,lane a d) := by
  obtain ⟨base_eq,_,choice⟩ := lane_rules a d
  change visit x p a d 0 =
    mixedRead x (base (lane a d)) 4 p (launch (base (lane a d)) 4 (start (lane a d)))
  rw [base_eq,← visit_zero]
  rcases choice with eq|eq
  · rw [eq]
  · rw [eq]; exact return_value h p a d

theorem recover : mixedRead x = spread (extraRead x) := by
  funext s k p r
  let n := (k-4)/p.val
  let d := jump s k r
  let a := s-n*d.val
  have row : a+n*d.val = s := by unfold a; ring
  have key : 4+n*p.val=k := by unfold n; rw [div_mul_cancel₀ _ p.property]; ring
  have cell : visit x p a d n = mixedRead x s k p r := by
    simp only [visit]
    rw [row,key]
    unfold d
    rw [launch_jump]
  exact cell.symm.trans ((same_block h p a d n).symm.trans (lane_value h p a d))

end LegendrePairs.Order25.FifthCensus.GapPair.Reset
end
