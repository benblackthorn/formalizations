module

public import Order25LinesStatement
import Order25LinesMoves
import Order25LinesPull
import Mathlib.Tactic.Ring

/-! When the row kernel has order five, recover the direction and phase data from ordinary
equivalence and deduce the equivalence criterion. -/

public section

namespace LegendrePairs.Order25.Lines

attribute [local instance] primeFiveFact

variable {B C : Chart} {R S : Equiv.Perm Axis} {α β : Axis → F} {q e : F}

theorem direction_read (h : Pull B C R S α β)
    (hs : ∀ j : Axis, (S j).1 = q*j.1+e) (i : Axis) (k : F) :
    C.π k i.1 = ((S (k,1)).2-(S (k,0)).2) * B.π (q*k+e) (R i).1 +
      (β (k,1) - β (k,0)) := by
  calc
    _ = A C i (k,1) - A C i (k,0) := by simp only [A]; ring
    _ = _ := by
      rw [h i (k,1),h i (k,0)]
      simp only [A,hs]
      ring

theorem to_read (hb : Five B) (h : Ordinary B C) : Reach B C := by
  obtain ⟨R,S,α,β,h⟩ := h
  obtain ⟨q,e,hq,hs⟩ := slot_affine hb h
  have nz (k : F) : (S (k,1)).2-(S (k,0)).2 ≠ 0 := by
    intro hz
    have same : S (k,1) = S (k,0) :=
      Prod.ext ((hs (k,1)).trans (hs (k,0)).symm) (sub_eq_zero.mp hz)
    exact (one_ne_zero : (1 : F) ≠ 0) (congrArg Prod.snd (S.injective same))
  have first (i : Axis) : (R i).1 = (R (i.1,0)).1 := by
    have hh := (direction_read h hs i 0).symm.trans
      (direction_read h hs (i.1,0) 0)
    exact (B.π (q*0+e)).injective (mul_left_cancel₀ (nz 0) (add_right_cancel hh))
  let r : Equiv.Perm F :=
    { toFun := fun s => (R (s,0)).1
      invFun := fun t => (R.symm (t,0)).1
      left_inv := by
        intro s
        let i := R.symm ((R (s,0)).1,0)
        have hi : (R i).1 = (R (s,0)).1 := by simp [i]
        change i.1 = s
        apply (C.π 0).injective
        have h₁ := direction_read h hs i 0
        rw [hi] at h₁
        exact h₁.trans (direction_read h hs (s,0) 0).symm
      right_inv := by
        intro t
        exact (first (R.symm (t,0))).symm.trans
          (congrArg Prod.fst (R.apply_symm_apply (t,0))) }
  refine ⟨r,q,e, (fun s => α (s,0)+(R (s,0)).2*e),
    (fun s => q*(R (s,0)).2), (fun k => (S (k,1)).2-(S (k,0)).2),
    (fun k => (S (k,0)).2), (fun k => β (k,1)-β (k,0)),
    (fun k => β (k,0)), hq,nz,?_,?_⟩
  · exact fun k s => direction_read h hs (s,0) k
  · intro k s
    have hr : r s = (R (s,0)).1 := rfl
    calc
      C.D k s = A C (s,0) (k,0) := by simp [A]
      _ = _ := by
        rw [h (s,0) (k,0),hr]
        simp only [A,hs]
        ring

/-- Exact exponent-level ordinary equivalence, on the five-shift arm. -/
theorem exact_five (hb : Five B) : Ordinary B C ↔ Reach B C :=
  ⟨to_read hb,realize⟩

end LegendrePairs.Order25.Lines
