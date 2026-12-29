module

public import RFT41OrdinaryGauge
public import RFT41OrdinaryProjective

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module
open scoped Classical

open scoped LinearAlgebra.Projectivization

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] (L : I → Dual ℂ E) (j : I)

omit [Fintype I] [DecidableEq I] [FiniteDimensional ℂ E] in
theorem normalized (p : complement L) : normalize L j p.val ∈ chart L j := by
  constructor
  · rw [normalize, map_smul, smul_eq_mul, inv_mul_cancel₀ (p.property j)]
  · intro i
    rw [normalize, map_smul, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero (p.property j)) (p.property i)

omit [Fintype I] [DecidableEq I] [FiniteDimensional ℂ E] in
theorem affine_ne (x : chart L j) : x.val ≠ 0 := by
  intro he
  have h := x.property.2 j
  rw [he, map_zero] at h
  exact h rfl

/-- Projective complement point represented by a normalized affine point. -/
noncomputable abbrev line (x : chart L j) : complement L :=
  ⟨Projectivization.mk ℂ x.val (affine_ne L j x),
    (mk_complement L _ _).mpr x.property.2⟩

/-- A genuine homeomorphism for the projective complement. No
continuity of a chosen projective representative is assumed. -/
noncomputable def decone : complement L ≃ₜ chart L j where
  toFun p := ⟨normalize L j p.val, normalized L j p⟩
  invFun := line L j
  left_inv p := by
    apply Subtype.ext
    let x : chart L j := ⟨normalize L j p.val, normalized L j p⟩
    exact ((Projectivization.mk_eq_mk_iff' ℂ x.val p.val.rep (affine_ne L j x)
      p.val.rep_ne_zero).mpr ⟨(L j p.val.rep)⁻¹, rfl⟩).trans (Projectivization.mk_rep p.val)
  right_inv x := by
    apply Subtype.ext
    change normalize L j (Projectivization.mk ℂ x.val (affine_ne L j x)) = x.val
    rw [normalize_mk, x.property.1, inv_one, one_smul]
  continuous_toFun := by
    have hc : Continuous (fun p : complement L => normalize L j p.val) := by
      rw [continuous_iff_continuousAt]
      intro p
      exact (normalize_at L j p.val (p.property j)).comp continuous_subtypeVal.continuousAt
    exact hc.subtype_mk (normalized L j)
  continuous_invFun := by
    have hc := Projectivization.continuous_mk (K := ℂ) continuous_subtypeVal (affine_ne L j)
    exact hc.subtype_mk (fun x => (line L j x).property)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
