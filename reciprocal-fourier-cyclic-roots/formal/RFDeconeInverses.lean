module

public import RFDeconePoint

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart

variable {I E ι : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)
  [Fintype ι] (b : Module.Basis ι ℂ P.T) {S : Type*} [CommRing S] [Algebra ℂ S]

/-- Only incident labels use the scaling cᵢ/wᵢ. Here w is the original
special weight; these denominators do not change under perturbation. -/
noncomputable abbrev factor (C : Circuit I E) (i : I) := C.c i / C.w i

theorem factor_ne (C : Circuit I E) (i : I) (hi : i ∈ C.R) :
    factor C i ≠ 0 := div_ne_zero (C.c_ne i hi) (C.w_ne i)

/-- Recover ambient inverse variables by undoing the scaling on circuit labels. -/
noncomputable abbrev ambientInv (C : Circuit I E) (t : S) (d : I → S) (i : I) :=
  if i ∈ C.R then factor C i • (t * d i) else d i

/-- Convert ambient inverse variables to their scaled chart values. -/
noncomputable abbrev chartInv (C : Circuit I E) (s : S) (h : I → S) (i : I) :=
  if i ∈ C.R then (factor C i)⁻¹ • (s * h i) else h i

theorem times_smul (v r : S) (c : ℂ) : v * (c • r) = c • (v * r) := by
  rw [Algebra.smul_def, Algebra.smul_def]
  ring

theorem ambient_chart (C : Circuit I E) (s t : S) (hst : s * t = 1) (h : I → S) :
    ambientInv C t (chartInv C s h) = h := by
  funext i
  by_cases hi : i ∈ C.R
  · rw [ambientInv, ite_eq_left hi, chartInv, ite_eq_left hi, times_smul, ← mul_assoc,
      mul_comm t s, hst, one_mul, ← mul_smul, mul_inv_cancel₀ (factor_ne C i hi), one_smul]
  · rw [ambientInv, ite_eq_right hi, chartInv, ite_eq_right hi]

theorem chart_ambient (C : Circuit I E) (s t : S) (hst : s * t = 1) (d : I → S) :
    chartInv C s (ambientInv C t d) = d := by
  funext i
  by_cases hi : i ∈ C.R
  · rw [chartInv, ite_eq_left hi, ambientInv, ite_eq_left hi, times_smul, ← mul_assoc, hst,
      one_mul, ← mul_smul, inv_mul_cancel₀ (factor_ne C i hi), one_smul]
  · rw [chartInv, ite_eq_right hi, ambientInv, ite_eq_right hi]

theorem row_apply (C : Circuit I E) (z : Ambient E S) (i : I) :
    z (C.row i) = factor C i • z (C.ell i) := map_smul z (factor C i) (C.ell i)

theorem scale_ambient (C : Circuit I E) (s t : S) (hst : s * t = 1)
    (d : I → S) (i : I) (hi : i ∈ C.R) :
    s * ambientInv C t d i = factor C i • d i := by
  rw [ambientInv, ite_eq_left hi, times_smul, ← mul_assoc, hst, one_mul]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart
