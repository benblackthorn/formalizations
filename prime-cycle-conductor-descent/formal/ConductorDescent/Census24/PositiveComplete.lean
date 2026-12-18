module

import ConductorDescent.Census24.PositiveSurvive
public import ConductorDescent.Census24.PositiveProjection
import ConductorDescent.Census24.PositiveSlotSum

/-!
# Every matched refinement of a good parity row survives the positivity test

Exchange opposite columns so that the first slot comes from
the later column. This leaves both projection magnitudes
unchanged. The two ordered choices now give a surviving pair.
-/

public section

namespace ConductorDescent.Pentagon.Positive

open Finset

private theorem unchanged (F : Frame 5 4) (u v : Bool) (j : ZMod 4)
    (l : List ℕ) (z : ℕ × ℕ) :
    |projection (change u v F) j l z| = |projection F j l z| := by
  have hm : (j+2).val%2 = j.val%2 := by revert j; decide
  have hs : j+2+2 = j := by revert j; decide
  simp only [projection, change, hm, hs]
  generalize (if j.val%2 == 0 then u else v) = b
  cases b
  · rfl
  have h (d : Digit 5) : (F (j+2) d : ℤ)-F j d = -((F j d : ℤ)-F (j+2) d) :=
    (neg_sub _ _).symm
  simp only [ite_true, h, neg_mul, sum_neg_distrib, abs_neg]

theorem represented {F G : Frame 5 4} {x : ℕ}
    (hm : Matches False F G) (hg : Parity.Good (Parity.read x))
    (hp : parent (m := 2) F = Parity.read x) :
    ∃ a < 462, ∃ b < 462, ∃ u v, admissible x a b ∧ F = change u v (build x a b) := by
  obtain ⟨a,ha,b,hb,u,v,hs,ht,he⟩ := realized hm.left.size hp
  refine ⟨a,ha,b,hb,u,v,admissible_of hg ha hb hs ht ?_,he⟩
  intro z hz
  have hv := positivity hm.linked hz
  rw [he, unchanged, unchanged] at hv
  rw [← slot_sum hg (by decide : 0 < 2),
    ← slot_sum hg (by decide : 1 < 2)]
  exact hv

end ConductorDescent.Pentagon.Positive
