module

public import RFCircuitFrame

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)

/-- Intersection of the gauge kernel and the marked circuit row kernel. -/
noncomputable abbrev Frame.T : Submodule ℂ E :=
  LinearMap.ker P.α ⊓ LinearMap.ker (D.row P.a)

theorem Frame.origin (i : I) (hi : i ∈ D.R) : D.row i P.u = 0 :=
  (D.row_zero i hi P.u).mpr (P.point i hi)

theorem Frame.direction (i : I) (hi : i ∈ D.R) : D.row i P.v = 1 :=
  (D.row_one i hi P.v).mpr (P.solved i hi)

theorem Frame.outside (j : I) (hj : j ∈ D.Rᶜ) : D.ell j P.u ≠ 0 :=
  mt (D.incident P.u_ne P.point j).mp (Finset.mem_compl.mp hj)

theorem Frame.tangent_gauge (x : P.T) : P.α x = 0 := x.property.1

theorem Frame.tangent_anchor (x : P.T) : D.row P.a x = 0 := x.property.2

theorem Frame.separate (x y : E) (ha : P.α x = P.α y)
    (hr : ∀ i ∈ D.R, D.row i x = D.row i y) : x = y := by
  have hc : D.common (x - y) := by
    intro i hi
    apply (D.row_zero i hi _).mp
    rw [map_sub, hr i hi, sub_self]
  obtain ⟨t, ht⟩ := D.common_multiple P.u_ne P.point hc
  have hz := congrArg P.α ht
  rw [map_smul, P.unit, smul_eq_mul, mul_one, map_sub, ha, sub_self] at hz
  rw [hz, zero_smul] at ht
  exact sub_eq_zero.mp ht.symm

/-- The original projective and radial directions complement the tangent
space for any normalized direction d. -/
theorem Frame.extend_zero (d : E) (hd : P.α d = 0) (hn : D.row P.a d = 1)
    (L : Module.Dual ℂ E) (hu : L P.u = 0) (hv : L d = 0)
    (ht : ∀ k : P.T, L k = 0) : ∀ x, L x = 0 := by
  intro x
  let z := x - P.α x • P.u - D.row P.a x • d
  have hz : z ∈ P.T := by
    constructor
    · change P.α (x - P.α x • P.u - D.row P.a x • d) = 0
      rw [map_sub, map_sub, map_smul, map_smul, P.unit, hd, smul_eq_mul, mul_one,
        sub_self, smul_zero, sub_self]
    · change D.row P.a (x - P.α x • P.u - D.row P.a x • d) = 0
      rw [map_sub, map_sub, map_smul, map_smul, P.origin _ P.anchor, hn,
        smul_zero, sub_zero, smul_eq_mul, mul_one, sub_self]
  have he : L (x - P.α x • P.u - D.row P.a x • d) = 0 := ht ⟨z, hz⟩
  rwa [map_sub, map_sub, map_smul, map_smul, hu, hv, smul_zero, smul_zero,
    sub_zero, sub_zero] at he

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit
