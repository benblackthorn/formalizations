module

public import RFDeconeInverses

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart

variable {I E ι : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)
  [Fintype ι] (b : Module.Basis ι ℂ P.T) {S : Type*} [CommRing S] [Algebra ℂ S]

theorem pole_product (s t : S) (hst : s * t = 1) (x : ι → S) (d : I → S) (i : I) :
    point P b s x (D.ell i) * ambientInv D t d i = pole P b s x i * d i := by
  by_cases hi : i ∈ D.R
  · have h : point P b s x (D.ell i) * ambientInv D t d i =
        point P b s x (D.row i) * (t * d i) := by
      rw [row_apply, ambientInv, ite_eq_left hi, Algebra.smul_def, Algebra.smul_def]
      ring
    rw [h, point_incident P b s x i hi]
    calc
      _ = (s * t) * (pole P b s x i * d i) := by ring
      _ = _ := by rw [hst, one_mul]
  · rw [point_exterior P b s x i (Finset.mem_compl.mpr hi), ambientInv, ite_eq_right hi]

/-- Recover the inverse radial scale from the marked reciprocal. -/
noncomputable abbrev unscale (h : I → S) : S := (factor D P.a)⁻¹ • h P.a

theorem unscale_anchor (z : Ambient E S) (h : I → S) (hp : ∀ i, z (D.ell i) * h i = 1) :
    z (D.row P.a) * unscale P h = 1 := by
  rw [row_apply, unscale, times_smul]
  have he : (factor D P.a • z (D.ell P.a)) * h P.a =
      factor D P.a • (z (D.ell P.a) * h P.a) := by
    rw [Algebra.smul_def, Algebra.smul_def, mul_assoc]
  rw [he, ← mul_smul, inv_mul_cancel₀ (factor_ne D _ P.anchor), one_smul, hp]

theorem unscale_ambient (t : S) (d : I → S) (hd : d P.a = 1) :
    unscale P (ambientInv D t d) = t := by
  rw [unscale, ambientInv, ite_eq_left P.anchor, ← mul_smul,
    inv_mul_cancel₀ (factor_ne D _ P.anchor), one_smul, hd, mul_one]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart
