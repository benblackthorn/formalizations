module

public import RFT41OrdinaryDefinitions
import Mathlib.Topology.Algebra.Module.FiniteDimension

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module
open scoped Classical

open scoped LinearAlgebra.Projectivization

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] (L : I → Dual ℂ E) (j : I)

/-- Scale the projective representative to make the selected form one. -/
noncomputable abbrev normalize (p : ℙ ℂ E) : E :=
  (L j p.rep)⁻¹ • p.rep

omit [Fintype I] [DecidableEq I] [FiniteDimensional ℂ E] in
theorem mk_complement (x : E) (hx : x ≠ 0) :
    Projectivization.mk ℂ x hx ∈ complement L ↔ ∀ i, L i x ≠ 0 := by
  obtain ⟨a, h⟩ := Projectivization.exists_smul_eq_mk_rep ℂ x hx
  have he : (Projectivization.mk ℂ x hx).rep = (a : ℂ) • x := h.symm
  constructor
  · intro hp i hi
    have hn := hp i
    rw [he, map_smul, hi, smul_zero] at hn
    exact hn rfl
  · intro hp i
    rw [he, map_smul, smul_eq_mul]
    exact mul_ne_zero a.ne_zero (hp i)

omit [Fintype I] [DecidableEq I] [FiniteDimensional ℂ E] in
/-- This identity is valid also on the excluded gauge hyperplane,
without asserting continuity at a zero denominator. -/
theorem normalize_mk (x : E) (hx : x ≠ 0) :
    normalize L j (Projectivization.mk ℂ x hx) = (L j x)⁻¹ • x := by
  obtain ⟨a, h⟩ := Projectivization.exists_smul_eq_mk_rep ℂ x hx
  have he : (Projectivization.mk ℂ x hx).rep = (a : ℂ) • x := h.symm
  rw [normalize, he, map_smul, smul_eq_mul, mul_inv_rev,
    smul_smul, mul_assoc, inv_mul_cancel₀ a.ne_zero, mul_one]

omit [Fintype I] [DecidableEq I] in
theorem normalize_at (p : ℙ ℂ E) (hp : L j p.rep ≠ 0) :
    ContinuousAt (normalize L j) p := by
  let x : {v : E // v ≠ 0} := ⟨p.rep, p.rep_ne_zero⟩
  have hq : Projectivization.mk' ℂ x = p := Projectivization.mk_rep p
  rw [← hq]
  have hmap := Projectivization.isOpenQuotientMap_mk' (K := ℂ) (V := E)
  apply (hmap.continuousAt_comp_iff (x := x) (g := normalize L j)).mp
  have he : normalize L j ∘ Projectivization.mk' ℂ =
      fun y : {v : E // v ≠ 0} => (L j y.val)⁻¹ • y.val := by
    funext y
    exact normalize_mk L j y.val y.property
  rw [he]
  have hc : Continuous (fun y : {v : E // v ≠ 0} => L j y.val) :=
    (L j).continuous_of_finiteDimensional.comp continuous_subtypeVal
  have hc' : ContinuousAt (fun y : {v : E // v ≠ 0} => L j y.val) x := hc.continuousAt
  exact (hc'.inv₀ hp).smul continuous_subtypeVal.continuousAt

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
