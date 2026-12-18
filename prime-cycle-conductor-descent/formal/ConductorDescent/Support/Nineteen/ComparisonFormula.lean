module

public import ConductorDescent.Statements.NineteenColumns
public import ConductorDescent.SmallNorm.PositionBlocks

/-!
# The additive time coordinate of the product of weighted sites
-/

public section

namespace ConductorDescent.Statements



namespace Order19

open Boundary Finset
open SmallNorm (weighted difference)

variable {B : Row} {D : Multiset ℂ} {w v : ℂ}

private theorem moment_sites (B : Row) (D : Multiset ℂ) (X : Finset Time) (z : ℂ) :
    moment B D X z = (weighted B D X.val z / weighted B D X.val z⁻¹).toAdd := by
  change _ = ((∏ x ∈ X, x ^ D.count (z * B x)) / ∏ x ∈ X, x ^ D.count (z⁻¹ * B x)).toAdd
  rw [toAdd_div,toAdd_prod,toAdd_prod,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [toAdd_pow,toAdd_pow,nsmul_eq_mul,nsmul_eq_mul,mul_sub,mul_comm _ x.toAdd,
    mul_comm _ x.toAdd]

theorem variation_eq (B : Row) (D : Multiset ℂ) (X : Finset Time) (w v d : ℂ) :
    variation B D X w v d = (SmallNorm.profile B D X.val w v d).toAdd := by
  rw [variation,moment_sites,moment_sites,SmallNorm.profile,SmallNorm.strip,SmallNorm.strip,
    inv_div,inv_div,inv_div_inv,inv_div_inv,toAdd_mul]
  simp only [toAdd_div]
  abel

private theorem full_moment (nw : w ≠ 0) (B : Row) (D : Multiset ℂ) (v d : ℂ) :
    variation B D univ w v d =
      (difference (w / v) (SmallNorm.moment B D) (d / w)).toAdd := by
  rw [variation,moment_sites,moment_sites,SmallNorm.difference_apply,
    div_mul_div_cancel₀ nw,toAdd_div]
  rfl

theorem constant_iff : ConstantMoment B D ↔ SmallNorm.RectangleLaw (SmallNorm.moment B D) := by
  constructor
  · intro h r hr d hd e he w nw
    have nr := letter_ne_zero (by decide : 5 ≠ 0) hr
    have same : w / (w / r) = r := div_div_cancel₀ nw
    obtain ⟨c,eq⟩ := h w (w / r) nw (div_ne_zero nw nr) (by rwa [same])
    apply Multiplicative.toAdd.injective
    have hit := (eq d hd).trans (eq e he).symm
    rwa [full_moment nw,full_moment nw,same] at hit
  intro law w v nw _ hv
  refine ⟨variation B D univ w v 1,fun d hd => ?_⟩
  rw [full_moment nw,full_moment nw,law _ hv d hd 1 (one_pow _) w nw]

end Order19

end ConductorDescent.Statements
