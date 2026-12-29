module

public import RFLocalUniqueness

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart

variable {I E ι : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)
  [Fintype ι] (b : Module.Basis ι ℂ P.T) {S : Type*} [CommRing S] [Algebra ℂ S]

/-- A test-algebra point of the original vector space is a linear map
on its dual. No choice of ambient coordinates is necessary. -/
abbrev Ambient (E S : Type*) [AddCommGroup E] [Module ℂ E]
    [CommRing S] [Algebra ℂ S] := Module.Dual ℂ E →ₗ[ℂ] S

/-- Evaluation at a vector scaled by an algebra element. -/
noncomputable abbrev atom (y : E) (a : S) : Ambient E S :=
  (Module.Dual.eval ℂ E y).smulRight a

omit [FiniteDimensional ℂ E] in
theorem atom_apply (y : E) (a : S) (L : Module.Dual ℂ E) :
    atom y a L = L y • a := rfl

/-- Ambient functional from the incident vector, radius and tangent coordinates. -/
noncomputable abbrev point (s : S) (x : ι → S) : Ambient E S :=
  atom P.u 1 + s • (atom P.v 1 + ∑ k, atom (b k : E) (x k))

theorem point_apply (s : S) (x : ι → S) (L : Module.Dual ℂ E) :
    point P b s x L = algebraMap ℂ S (L P.u) +
      s * (algebraMap ℂ S (L P.v) + turn P b x L) := by
  simp only [point, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    atom_apply, turn, smul_eq_mul, Algebra.smul_def, mul_one]

theorem point_gauge (s : S) (x : ι → S) : point P b s x P.α = 1 := by
  simp only [point_apply, P.unit, P.gauge, turn, P.tangent_gauge, zero_smul,
    Finset.sum_const_zero, map_zero, map_one, mul_zero, add_zero]

theorem point_anchor (s : S) (x : ι → S) : point P b s x (D.row P.a) = s := by
  simp only [point_apply, P.origin _ P.anchor, P.direction _ P.anchor, turn,
    P.tangent_anchor, zero_smul, Finset.sum_const_zero, map_zero, map_one, mul_one,
    add_zero, zero_add]

theorem point_incident (s : S) (x : ι → S) (i : I) (hi : i ∈ D.R) :
    point P b s x (D.row i) = s * pole P b s x i := by
  rw [point_apply, P.origin i hi, P.direction i hi, map_zero, map_one, zero_add, pole,
    ite_eq_left hi]

theorem point_exterior (s : S) (x : ι → S) (i : I) (hi : i ∈ D.Rᶜ) :
    point P b s x (D.ell i) = pole P b s x i := by
  rw [point_apply, pole, ite_eq_right (Finset.mem_compl.mp hi), ray]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart
