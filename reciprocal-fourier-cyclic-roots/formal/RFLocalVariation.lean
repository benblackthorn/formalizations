module

public import RFLocalRows
public import RFChartBoundary

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart

variable {I E ι : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)
  [Fintype ι] (b : Module.Basis ι ℂ P.T) {S : Type*} [CommRing S] [Algebra ℂ S]

theorem normal_deform (m : I → ℂ) (ε : ℂ) (x : ι → S) (d : I → S) :
    normalRow P b (D.deform m ε) x d =
      normalRow P b D.w x d + algebraMap ℂ S ε * normalRow P b m x d := by
  simp only [normalRow, Circuit.deform, Algebra.smul_def, map_add, map_mul, add_mul,
    mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

theorem radial_deform (m : I → ℂ) (ε : ℂ) (s : S) (x : ι → S) (d : I → S) :
    radialRow P b (D.deform m ε) s x d =
      radialRow P b D.w s x d + algebraMap ℂ S ε * radialRow P b m s x d := by
  unfold radialRow
  rw [normal_deform]
  simp only [Circuit.deform, Finset.sum_add_distrib, ← Finset.mul_sum, map_add, map_mul]
  ring

theorem incident_deform (m : I → ℂ) (ε : ℂ) (d : I → S)
    (L : I → ℂ) (J : Finset I) :
    ∑ i ∈ J, (D.deform m ε i * L i) • d i =
      (∑ i ∈ J, (D.w i * L i) • d i) +
        algebraMap ℂ S ε * ∑ i ∈ J, (m i * L i) • d i := by
  simp only [Circuit.deform, Algebra.smul_def, map_add, map_mul, add_mul, mul_assoc,
    Finset.sum_add_distrib, Finset.mul_sum]

omit [Fintype ι] in
theorem angle_deform (m : I → ℂ) (ε : ℂ) (s : S) (d : I → S) (k : ι) :
    angleRow P b (D.deform m ε) s d k =
      angleRow P b D.w s d k + algebraMap ℂ S ε * angleRow P b m s d k := by
  unfold angleRow
  rw [incident_deform (D := D) m ε d (fun i => D.row i (b k)),
    incident_deform (D := D) m ε d (fun i => D.ell i (b k))]
  ring

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart
