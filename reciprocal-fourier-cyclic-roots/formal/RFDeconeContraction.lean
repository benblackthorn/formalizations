module

public import RFDeconeDlog

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart

variable {I E ι : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)
  [Fintype ι] (b : Module.Basis ι ℂ P.T) {S : Type*} [CommRing S] [Algebra ℂ S]

theorem turn_sum (x : ι → S) (w : I → ℂ) (d : I → S)
    (L : I → Module.Dual ℂ E) (J : Finset I) :
    sumAt w d L J P.v + ∑ k, x k * sumAt w d L J (b k) =
      ∑ i ∈ J, w i • ((algebraMap ℂ S (L i P.v) + turn P b x (L i)) * d i) := by
  simp only [sumAt, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_mul, smul_add, turn, Finset.sum_mul, Finset.smul_sum]
  congr 1
  · simp only [Algebra.smul_def, map_mul, mul_assoc]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Algebra.smul_def, map_mul]
    ring

theorem inside_sum (w : I → ℂ) (s : S) (x : ι → S) (d : I → S)
    (hp : ∀ i, pole P b s x i * d i = 1) :
    sumAt w d D.row D.R P.v + ∑ k, x k * sumAt w d D.row D.R (b k) =
      algebraMap ℂ S (∑ i ∈ D.R, w i) := by
  rw [turn_sum P b, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := hp i
  rw [pole, ite_eq_left hi] at h
  rw [P.direction i hi, map_one, h, Algebra.smul_def, mul_one]

theorem scale_radial (w : I → ℂ) (s t : S) (hst : s * t = 1) (x : ι → S) (d : I → S)
    (hp : ∀ i, pole P b s x i * d i = 1) :
    s * dlog D w (ambientInv D t d) P.v +
        ∑ k, x k * (s * dlog D w (ambientInv D t d) (b k)) =
      radialRow P b w s x d := by
  have he : normalRow P b w x d =
      sumAt w d D.ell D.Rᶜ P.v + ∑ k, x k * sumAt w d D.ell D.Rᶜ (b k) :=
    (turn_sum P b x w d D.ell D.Rᶜ).symm
  rw [radialRow, he, ← inside_sum P b w s x d hp]
  simp only [scale_dlog D w s t hst, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have h (k : ι) : x k * (s * sumAt w d D.ell D.Rᶜ (b k)) =
      s * (x k * sumAt w d D.ell D.Rᶜ (b k)) := by ring
  ring

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart
