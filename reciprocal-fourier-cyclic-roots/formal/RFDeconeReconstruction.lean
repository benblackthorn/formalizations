module

public import RFDeconeProjection

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart

variable {I E ι : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)
  [Fintype ι] (b : Module.Basis ι ℂ P.T) {S : Type*} [CommRing S] [Algebra ℂ S]

theorem form_coordinates (L : Module.Dual ℂ E) :
    L = L P.u • P.α + L P.v • D.row P.a +
      ∑ k, L (b k) • readCoord P b k := by
  classical
  let H := L - (L P.u • P.α + L P.v • D.row P.a +
      ∑ k, L (b k) • readCoord P b k)
  have hu : H P.u = 0 := by
    simp [H, LinearMap.sum_apply, P.unit, P.origin _ P.anchor, coord_u, smul_eq_mul]
  have hv : H P.v = 0 := by
    simp [H, LinearMap.sum_apply, P.gauge, P.direction _ P.anchor, coord_v, smul_eq_mul]
  have ht : H.domRestrict P.T = 0 := by
    apply b.ext
    intro j
    change H (b j) = 0
    simp [H, LinearMap.sum_apply, P.tangent_gauge, P.tangent_anchor,
      coord_basis, smul_eq_mul, mul_ite]
  exact sub_eq_zero.mp (LinearMap.ext (P.extend_zero P.v P.gauge
    (P.direction _ P.anchor) H hu hv (fun y => DFunLike.congr_fun ht y)))

theorem point_coords (s : S) (x : ι → S) (k : ι) :
    point P b s x (readCoord P b k) = s * x k := by
  classical
  simp [coord_u, coord_v, coord_basis, ite_smul]

/-- Scaled tangent coordinates extracted from an ambient point. -/
noncomputable abbrev extractCoords (z : Ambient E S) (t : S) (k : ι) : S :=
  t * z (readCoord P b k)

theorem extract_point (s t : S) (hst : s * t = 1) (x : ι → S) :
    extractCoords P b (point P b s x) t = x := by
  funext k
  rw [extractCoords, point_coords, ← mul_assoc, mul_comm t s, hst, one_mul]

theorem point_extract (z : Ambient E S) (hg : z P.α = 1) (t : S)
    (hst : z (D.row P.a) * t = 1) :
    point P b (z (D.row P.a)) (extractCoords P b z t) = z := by
  apply LinearMap.ext
  intro L
  have he := congrArg z (form_coordinates P b L)
  rw [map_add, map_add, map_smul, map_smul, hg, map_sum] at he
  refine Eq.trans ?_ he.symm
  rw [point_apply, turn, mul_add, Finset.mul_sum]
  have hc : algebraMap ℂ S (L P.u) + z (D.row P.a) * algebraMap ℂ S (L P.v) =
      L P.u • (1 : S) + L P.v • z (D.row P.a) := by
    rw [Algebra.smul_def, Algebra.smul_def, mul_one, mul_comm (z (D.row P.a))]
  rw [← add_assoc, hc]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [extractCoords, Algebra.smul_def (L (b k))]
  calc
    _ = (z (D.row P.a) * t) * (algebraMap ℂ S (L (b k)) * z (readCoord P b k)) := by ring
    _ = _ := by rw [hst, one_mul, map_smul, Algebra.smul_def]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart
