module

public import BHP12DecoderSixty

public section

/- A certificate supplies only a representative and four field digits.
   Test all five positions and all five original input labels. A successful
   test recovers both the row permutation and every nonzero output slope. -/
noncomputable section

namespace Butson.DirectionLaw.Optimizer.Decoder
open Butson.ShiftChart.BaseComparison (exceptional)
local notation "Z" => (ZMod 5)
/-- Select the exceptional tuple or one of the eight other test families. -/
@[expose] def source : Option Test → Family 5
  | none => exceptional
  | some r => model r

private theorem accepted (r : Option Test) : Decoded (source r) := by
  cases r with
  | none => exact Or.inr (Or.inl attained)
  | some t =>
    refine Or.inr (Or.inr ⟨t,Equiv.refl Z,1,0,fun _ => 1,fun _ => 0,?_⟩)
    intro k s
    change model t k s = (1 : Z) * model t (1*k+0) s + 0
    simp only [one_mul,add_zero]

/-- Evaluate a relabelled tuple after normalizing its initial block by the inverse permutation. -/
@[expose] def sample (π : Family 5) (A B C D k s : Z) : Z :=
  π (A*k+B) ((π B).symm (C*s+D))

private theorem fit (f g σ : Equiv.Perm Z)
    (e : ∀ s, f s * (g (σ 1) - g (σ 0)) = g (σ s) - g (σ 0)) :
    At f g σ := by
  have nz : g (σ 1) - g (σ 0) ≠ 0 := by
    intro h
    exact (by decide : (1 : Z) ≠ 0) (σ.injective (g.injective (sub_eq_zero.mp h)))
  let c := unitAt (g (σ 1) - g (σ 0)) nz
  refine ⟨c⁻¹,-(c.inv * g (σ 0)),?_⟩
  intro s
  have h : c.val * f s = g (σ s) - g (σ 0) := (mul_comm c.val (f s)).trans (e s)
  have z := congrArg (fun t => c.inv*t) h
  change c.inv*(c.val*f s) = c.inv*(g (σ s)-g (σ 0)) at z
  rw [← mul_assoc,c.inv_val,one_mul,mul_sub] at z
  change f s = c.inv*g (σ s) + -(c.inv*g (σ 0))
  exact z.trans (sub_eq_add_neg _ _)

theorem certify (x y z : Hue) (r : Option Test) (A B C D : Z)
    (ha : A ≠ 0) (hc : C ≠ 0)
    (e : ∀ k s : Z, chart x y z k s *
      (sample (source r) A B C D k 1 - sample (source r) A B C D k 0) =
      sample (source r) A B C D k s - sample (source r) A B C D k 0) :
    Good x y z := by
  let σ := (fibre (unitAt C hc) D).trans ((source r) B).symm
  change Decoded (chart x y z)
  refine carry (accepted r) ?_
  apply pack _ _ σ (unitAt A ha) B
  intro k
  exact fit (chart x y z k) (source r (A*k+B)) σ (e k)

end Butson.DirectionLaw.Optimizer.Decoder
