module

import Mathlib.RingTheory.Nakayama
public import Cyc22EraseResidueSpan

public section

/- A projector in special c itself. The residue map is its
   ordinary marked localization; no localization or finiteness
   assumption on that algebra is used. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer
open scoped BigOperators Classical
open scoped Classical Pointwise

namespace Residue

variable {q : ℂ} {k : ↥(roster q)} {h w a : G → ℂ}
variable {c : Choice q k h w} {p : special c →ₐ[ℂ] ℂ}

/-- Idempotent on which multiplication by each element acts by its point value. -/
@[expose] def Selects (p : special c →ₐ[ℂ] ℂ) (e : special c) : Prop :=
  p e = 1 ∧ e*e = e ∧ ∀ x, e*x = e * algebraMap ℂ (special c) (p x)

theorem projector (u : Site c p) (m : Marks q k h w) (hq : IsPrimitiveRoot q 22)
    (data : radialData q k h w a) : ∃ e : special c, Selects p e := by
  let M := vanishing p
  have step : M ≤ (⊥ : Submodule (special c) (special c)) ⊔ M • M :=
    le_trans (le_of_eq (square_eq (cotangent u m hq data))) le_sup_right
  obtain ⟨e,he,kill⟩ :=
    Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
      (I:=M) (N:=⊥) (N':=M) (P:=M) (finitely_generated p) le_rfl step
  change p (e-1) = 0 at he
  rw [map_sub,map_one,sub_eq_zero] at he
  have sel (x : special c) : e*x = e * algebraMap ℂ (special c) (p x) := by
    have z : e * increment p x = 0 :=
      kill (Submodule.smul_mem_pointwise_smul (increment p x) e M (increment_mem p x))
    rw [increment_at,mul_sub,sub_eq_zero] at z
    exact z
  refine ⟨e,he,?_,sel⟩
  calc
    e*e = e * algebraMap ℂ (special c) (p e) := sel e
    _ = e := by rw [he,map_one,mul_one]

variable {S : Type} [CommRing S] [Algebra ℂ S]

/-- Canonical complex algebra map from scalars to the target algebra. -/
@[expose] def fromScalar : ℂ →ₐ[ℂ] S where
  toFun := algebraMap ℂ S
  map_zero' := map_zero (algebraMap ℂ S)
  map_one' := map_one (algebraMap ℂ S)
  map_add' := map_add (algebraMap ℂ S)
  map_mul' := map_mul (algebraMap ℂ S)
  commutes' _ := rfl

theorem marked_factor (c : Choice q k h w) (m : Marks q k h w)
    (hq : IsPrimitiveRoot q 22) (data : radialData q k h w a)
    (b : charge c ≠ 0) :
    ∃! p : special c →ₐ[ℂ] ℂ, Site c p ∧ ∃ e, Selects p e := by
  obtain ⟨p,u⟩ := marked_site c m hq data b
  exact ⟨p,⟨u,projector u m hq data⟩,fun _ v => unique v.1 u⟩

end Residue

end Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer
end
