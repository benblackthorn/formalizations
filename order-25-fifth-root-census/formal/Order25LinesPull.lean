module

public import Order25LinesStatement
import Order25LinesMoves
import Mathlib.Tactic.Ring

/-! Recover the first coordinates and affine action on the slots under pullback. -/

public section

namespace LegendrePairs.Order25.Lines

attribute [local instance] primeFiveFact

variable {B C : Chart} {R S : Equiv.Perm Axis} {α β : Axis → F}

/-- Pull the word back by the inverse permutation and reset its value at the origin to zero. -/
def reset (S : Equiv.Perm Axis) (v : Axis → F) (j : Axis) : F :=
  v (S.symm j) - v (S.symm (0,0))

theorem pull_shift (h : Pull B C R S α β) {v : Axis → F} (hv : Shift C v) :
    Shift B (reset S v) := by
  obtain ⟨_,T,a,ha⟩ := hv
  let U := (R.symm.trans T).trans R
  let b := fun i => v (S.symm (0,0)) + a (R.symm i) + α (R.symm i) -
    α (T (R.symm i))
  have e (i j : Axis) : A B (R i) j = A C i (S.symm j) - α i - β (S.symm j) := by
    rw [h i (S.symm j), S.apply_symm_apply]
    ring
  refine ⟨by simp [reset],U,b,?_⟩
  intro i j
  obtain ⟨x,rfl⟩ := R.surjective i
  simp only [U,b,reset,Equiv.trans_apply,Equiv.symm_apply_apply]
  rw [e (T x) j,e x j,ha x (S.symm j)]
  ring

/-- First-coordinate recovery is independent of the image of the
    original origin. The point 1 here is a target column coordinate. -/
theorem slot_affine (hb : Five B) (h : Pull B C R S α β) :
    ∃ q e : F, q ≠ 0 ∧ ∀ j : Axis, (S j).1 = q*j.1+e := by
  obtain ⟨c,hc⟩ := hb _ (pull_shift h (standard C 1))
  let t := (S.symm (0,0)).1
  have d (j : Axis) : c*(S j).1 = j.1-t := by
    simpa only [reset,t,Equiv.symm_apply_apply,one_mul] using (hc (S j)).symm
  let q := (S (1,0)).1 - (S (0,0)).1
  have inv : c*q = 1 := by
    unfold q
    rw [mul_sub,d (1,0),d (0,0)]
    ring
  have hn : c*q ≠ 0 := by rw [inv]; exact one_ne_zero
  have hq : q ≠ 0 := fun e => hn (by rw [e,mul_zero])
  have hn' : c ≠ 0 := fun e => hn (by rw [e,zero_mul])
  refine ⟨q,(S (0,0)).1,hq,?_⟩
  intro j
  apply mul_left_cancel₀ hn'
  rw [d j,mul_add,← mul_assoc,inv,d (0,0)]
  ring

theorem five_forward (hb : Five B) (h : Ordinary B C) : Five C := by
  obtain ⟨R,S,α,β,h⟩ := h
  obtain ⟨q,e,_,hs⟩ := slot_affine hb h
  intro v hv
  obtain ⟨c,hc⟩ := hb _ (pull_shift h hv)
  have d (j : Axis) : v j - v (S.symm (0,0)) = c*(q*j.1+e) := by
    simpa only [reset,Equiv.symm_apply_apply,hs] using hc (S j)
  refine ⟨c*q,?_⟩
  intro j
  calc
    v j = (v j - v (S.symm (0,0))) - (v (0,0) - v (S.symm (0,0))) := by
      rw [hv.1]
      ring
    _ = _ := by rw [d j,d (0,0)]; ring

end LegendrePairs.Order25.Lines
