module

public import Cyc22EraseSegreFlatLetters
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Cyc22EraseSegreFilterParam

public section

/- Lift a basis of the entire special algebra. No reducedness or
   generic degree is implicit in the choice of representatives. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
namespace Plane.Interior.Spread.FibreBasis
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {ι : Type} [Fintype ι]

theorem constant_term (P : Param) : P.coeff 0 = ev (0:ℂ) P := by
  change P.coeff 0 = Polynomial.aeval (0:ℂ) P
  rw [Polynomial.coeff_zero_eq_eval_zero,Polynomial.aeval_def]; rfl

theorem divide (P : Param) (hz : ev (0:ℂ) P = 0) :
    ∃ A : Param, P = Polynomial.X * A :=
  Polynomial.X_dvd_iff.mpr ((constant_term P).trans hz)

theorem ev_X (s : R) : ev s Polynomial.X = s := by
  change Polynomial.aeval s Polynomial.X = s
  rw [Polynomial.aeval_X]

theorem move_eval {s z : R} {t : ℂ} (hs : specialize z s = algebraMap ℂ (Fibre z) t)
    (P : Param) : specialize z (ev s P) = algebraMap ℂ (Fibre z) (ev t P) := by
  let e : ℂ →ₐ[ℂ] Fibre z :=
    { toRingHom := algebraMap ℂ (Fibre z), commutes' := fun _ => rfl }
  change specialize z (Polynomial.aeval s P) = e (Polynomial.aeval t P)
  rw [← Polynomial.aeval_algHom_apply,← Polynomial.aeval_algHom_apply,hs]; rfl

/-- Combination of the family with evaluated parameter polynomial coefficients. -/
@[expose] def blend (s : R) (B : ι → R) (f : ι → Param) : R :=
  ∑ i, ev s (f i) * B i

theorem blend_add (s : R) (B : ι → R) (f g : ι → Param) :
    blend s B (fun i => f i + g i) = blend s B f + blend s B g := by
  simp only [blend,map_add,add_mul,Finset.sum_add_distrib]

theorem blend_sub (s : R) (B : ι → R) (f g : ι → Param) :
    blend s B (fun i => f i - g i) = blend s B f - blend s B g := by
  simp only [blend,map_sub,sub_mul,Finset.sum_sub_distrib]

theorem blend_mul (s : R) (B : ι → R) (P : Param) (f : ι → Param) :
    blend s B (fun i => P * f i) = ev s P * blend s B f := by
  simp only [blend,map_mul,Finset.mul_sum,mul_assoc]

theorem blend_at {s z : R} {t : ℂ} (hs : specialize z s = algebraMap ℂ (Fibre z) t)
    (B : ι → R) (f : ι → Param) :
    specialize z (blend s B f) = combine (atSlot z B) (fun i => ev t (f i)) := by
  change specialize z (blend s B f) =
    ∑ i, algebraMap ℂ (Fibre z) (ev t (f i)) * specialize z (B i)
  simp only [blend,map_sum,map_mul,move_eval hs]

/-- Constant polynomial lifting a specified complex coefficient. -/
@[expose] def con (c : ι → ℂ) (i : ι) := algebraMap ℂ Param (c i)

end Plane.Interior.Spread.FibreBasis
end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
