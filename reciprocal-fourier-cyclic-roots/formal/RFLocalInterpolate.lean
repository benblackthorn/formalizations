module

public import RFLocalContract
public import RFLocalCoordinates

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart

variable {I E ι : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)
  [Fintype ι] (b : Module.Basis ι ℂ P.T) {S : Type*} [CommRing S] [Algebra ℂ S]

omit [Fintype ι] in
/-- Every ℂ-linear coefficient of the algebra-valued relation vanishes by
the same original labelled deletion. In particular every inverse is 1. -/
theorem inv_eq_one (d : I → S) (hd : d P.a = 1)
    (hv : ∑ i ∈ D.R, D.w i • (d i - 1) = 0)
    (ha : ∀ k, ∑ i ∈ D.R, (D.w i * D.row i (b k)) • d i = 0) :
    ∀ i ∈ D.R, d i = 1 := by
  intro i hi
  by_contra hn
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℂ (sub_ne_zero.mpr hn)
  let g := fun j => φ (d j - 1)
  have hg : g P.a = 0 := by simp [g, hd]
  let L : Module.Dual ℂ E := ∑ j ∈ D.R, (D.w j * g j) • D.row j
  have hL (x : E) : L x = ∑ j ∈ D.R, D.w j * g j * D.row j x := by
    simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have h' : L.domRestrict P.T = 0 := by
    apply b.ext
    intro k
    change L (b k) = 0
    rw [hL]
    refine Eq.trans ?_ ((congrArg φ (centered P b d ha k)).trans (map_zero φ))
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]
    dsimp only [g]
    ring
  have hu : ∑ j ∈ D.R, D.w j * g j * D.row j P.v = 0 := by
    refine Eq.trans ?_ ((congrArg φ hv).trans (map_zero φ))
    rw [map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [P.direction j hj, mul_one, map_smul, smul_eq_mul]
  have H := P.force P.v P.gauge (P.direction _ P.anchor) g hg hu
    (fun y => (hL y).symm.trans (DFunLike.congr_fun h' y))
  exact one_ne_zero (hφ.symm.trans (H i hi))

theorem exceptional_coordinates (x : ι → S) (d : I → S)
    (hp : ∀ i ∈ D.R, (1 + turn P b x (D.row i)) * d i = 1)
    (ha : ∀ k, ∑ i ∈ D.R, (D.w i * D.row i (b k)) • d i = 0) :
    x = 0 ∧ ∀ i ∈ D.R, d i = 1 := by
  have hd : d P.a = 1 := by
    simpa only [turn, P.tangent_anchor, zero_smul, Finset.sum_const_zero,
      add_zero, one_mul] using hp P.a P.anchor
  have hh := inv_eq_one P b d hd (contract P b x d hp ha) ha
  refine ⟨coords_zero P b x ?_, hh⟩
  intro i hi
  have he := hp i hi
  rw [hh i hi, mul_one] at he
  exact add_left_cancel (he.trans (add_zero _).symm)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart
