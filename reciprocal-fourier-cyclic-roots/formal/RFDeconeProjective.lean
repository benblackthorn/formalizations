module

public import RFDeconeDlog
public import RFDeconeProjection

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart

variable {I E ι : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)
  [Fintype ι] (b : Module.Basis ι ℂ P.T) {S : Type*} [CommRing S] [Algebra ℂ S]

theorem projective_u (w : I → ℂ) (s t : S) (x : ι → S) (d : I → S)
    (hp : ∀ i, pole P b s x i * d i = 1) :
    dlog D w (ambientInv D t d) P.u + radialRow P b w s x d =
      algebraMap ℂ S (∑ i, w i) := by
  have hu : dlog D w (ambientInv D t d) P.u = sumAt w d D.ell D.Rᶜ P.u := by
    rw [dlog_apply, ← Finset.sum_add_sum_compl D.R]
    have hi : ∑ i ∈ D.R, (w i * D.ell i P.u) • ambientInv D t d i = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [P.point i hi, mul_zero, zero_smul]
    rw [hi, zero_add]
    refine Finset.sum_congr rfl fun i hi' => ?_
    rw [ambientInv, ite_eq_right (Finset.mem_compl.mp hi')]
  rw [hu, radialRow, ← Finset.sum_add_sum_compl D.R w, map_add,
    add_left_comm]
  congr 1
  rw [normalRow, Finset.mul_sum, sumAt, ← Finset.sum_add_distrib, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := hp i
  rw [pole, ite_eq_right (Finset.mem_compl.mp hi)] at h
  calc
    _ = algebraMap ℂ S (w i) *
        ((algebraMap ℂ S (D.ell i P.u) + s * ray P b x i) * d i) := by
          simp only [Algebra.smul_def, map_mul]
          ring
    _ = _ := by rw [h, mul_one]

omit [Fintype ι] in
theorem extend_test (L : E →ₗ[ℂ] S) (hu : L P.u = 0) (hv : L P.v = 0)
    (ht : ∀ k, L (b k) = 0) : L = 0 := by
  have he : L.domRestrict P.T = 0 := by
    apply b.ext
    intro k
    exact ht k
  apply LinearMap.ext
  intro y
  have hz : L (transverse P y) = 0 := DFunLike.congr_fun he (transverse P y)
  change L y = 0
  rwa [transverse_apply, map_sub, map_sub, map_smul, map_smul, hu, hv, smul_zero,
    smul_zero, sub_zero, sub_zero] at hz

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart
