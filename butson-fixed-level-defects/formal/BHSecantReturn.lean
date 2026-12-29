module

public import BHSecantReturnStatement

import BHSecantOrbitMotion
import BHSecantOrbitRank

/-! Shifting ordinary frequencies by the centre turns the positive edge into the
return permutation. The reversed edge acts trivially. The cycles therefore
give a complete labelling for the rank calculation. -/

public section

namespace Butson.Secant.Orbit

open Equiv.Perm

variable {p : ℕ} [Fact p.Prime] (π : Equiv.Perm (ZMod p)) (c : ZMod p)

/-- In the shifted coordinate the unit twist acts by the two reflections. -/
theorem return_step (d : ZMod p) :
    c + leave π c 1 (entrance π c 1 d) = rho π c (c + d) := by
  change c + 1 * (c - π.symm (π c - 1 * (1 * (π (c + 1 * d) - π c)))) =
    2 * c - π.symm (2 * π c - π (c + d))
  simp only [one_mul, sub_sub_eq_add_sub, two_mul, add_sub_assoc]

private theorem constant_on_cycle {f : ZMod p → ℂ} (hf : Stable π {1} c f)
    {d d' : ZMod p} (h : (rho π c).SameCycle (c + d) (c + d')) : f d = f d' := by
  have step_eq (y : ZMod p) : f (rho π c y - c) = f (y - c) := by
    have e := return_step π c (y - c)
    rw [add_sub_cancel] at e
    rw [← e, add_sub_cancel_left]
    exact (hf 1 (Set.mem_singleton _) _).1
  have iter (i : ℕ) : f (((rho π c) ^ i) (c + d) - c) = f d := by
    induction i with
    | zero => rw [pow_zero, one_apply, add_sub_cancel_left]
    | succ i ih => rw [pow_succ', mul_apply, step_eq, ih]
  obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
  simpa only [hi, add_sub_cancel_left] using (iter i).symm

/-- The cycle of the shifted frequency gives all ordinary-block labels. -/
def returnCode : Code π {1} c (Cycles π c) where
  label d := Quotient.mk _ (c + d)
  onto q := by
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
    exact ⟨x - c, by simp only [add_sub_cancel]⟩
  stable := by
    intro u hu d
    obtain rfl := Set.mem_singleton_iff.mp hu
    constructor
    · simp only [return_step]
      exact Quotient.sound (sameCycle_apply_left.mpr (SameCycle.refl _ _))
    · rw [leave_entrance]
  connect _ hf _ _ h := constant_on_cycle π c hf (Quotient.exact h)

/-- Applying the common dimension rule counts all cycles, including fixed points. -/
theorem single_rank_of_code (rank : CodeRank) : SingleRank := by
  intro q _ σ
  exact rank (Set.mem_singleton 1) (L := Cycles σ) (returnCode σ)

/-- The real count is the dimension of the modes fixed by the generator. -/
theorem single_rank : SingleRank := single_rank_of_code rank_of_code

end Butson.Secant.Orbit
