module

public import PSDifference
public import PSDirectionData
import PSEvalProofs

/-! Restriction of directional derivatives to translates of a subspace. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

private theorem translated_completion (drop : EvalShiftDrop) {n t e : ℕ}
    (g p : Coeff n (e + 1)) (L : V t →ᵃ[F] V n) (z a : V n) :
    ∃ q : Coeff t e, ∀ y, eval g (L y) + eval q y =
      eval g (z + L y) + eval p (z + L y + a) + eval p (z + L y) := by
  obtain ⟨shift, hshift⟩ := drop n e g z
  obtain ⟨perturb, hperturb⟩ := drop n e p a
  obtain ⟨r, hr⟩ := exists_eval_comp_affine shift L
  obtain ⟨s, hs⟩ := exists_eval_comp_affine perturb (AffineMap.const F (V t) z + L)
  refine ⟨r + s, fun y => ?_⟩
  have hadd : eval (r + s) y = eval r y + eval s y := by
    simp only [eval, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [hadd, hr, hshift, hs, hperturb, ← add_assoc, add_comm (eval g (L y + z)),
    CharTwo.add_cancel_left, add_comm (L y) z, ← add_assoc]
  rfl

/-- In fixed coordinates on the subspace, every bad translate gives a biased
lower-degree completion of the same restricted derivative. -/
theorem direction_restriction : EvalShiftDrop → DirectionRestriction := by
  intro drop n t d hd
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  intro f U X a
  let L := (U.subtype.comp X.toLinearMap).toAffineMap
  obtain ⟨deriv, hderiv⟩ := drop n (e + 1) f a
  obtain ⟨g, hg⟩ := exists_eval_comp_affine deriv L
  refine ⟨g, fun y => (hg y).trans (hderiv _), ?_⟩
  rintro b ⟨z, p, hb⟩
  obtain ⟨q, hq⟩ := translated_completion drop deriv p L z a
  refine ⟨q, hb.trans_eq (congrArg abs ?_)⟩
  symm
  unfold uniformMean
  rw [Fintype.card_congr X.toEquiv]
  refine congrArg (· / _) (Fintype.sum_equiv X.toEquiv _ _ ?_)
  intro y
  rw [hg, hq, hderiv]
  rfl

end PolynomialSums
