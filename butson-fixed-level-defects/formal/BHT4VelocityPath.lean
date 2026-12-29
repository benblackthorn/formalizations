module

public import BHT4VelocityBracket
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Instances.Matrix

public section

/- Concrete velocities of real curves of complex matrices. No choice
   of matrix norm or identification with an abstract tangent space. -/
namespace BHT4Block.Velocity

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Entrywise derivative at zero of a continuous path in the set through the identity. -/
@[expose] def IsVelocity (K : Set (Matrix I I ℂ)) (X : Matrix I I ℂ) : Prop :=
  ∃ γ : ℝ → Matrix I I ℂ, γ 0 = 1 ∧ Continuous γ ∧ (∀ t, γ t ∈ K) ∧
    ∀ i j, HasDerivAt (fun t => γ t i j) (X i j) 0

/-- Transport the diagonal path of exponentials into the chosen basis. -/
@[expose] noncomputable def path (E : Matrix I J ℂ) (L : Matrix J I ℂ) (v : J → ℂ)
    (t : ℝ) : Matrix I I ℂ :=
  slice E L (fun j => Complex.exp ((t : ℂ) * v j))

private theorem entry_exp (w : ℂ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ)*w))
      (Complex.exp ((s : ℂ)*w) * w) s := by
  have cast : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) s := by
    simpa only [Complex.ofReal_one] using (hasDerivAt_id' s).ofReal_comp
  simpa only [one_mul] using (cast.mul_const w).cexp

omit [Fintype I] [DecidableEq I] in
private theorem entry (E : Matrix I J ℂ) (L : Matrix J I ℂ)
    (v : J → ℂ) (i j : I) :
    slice E L v i j = ∑ k, E i k * v k * L k j := by
  rw [slice, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]

omit [Fintype I] [DecidableEq I] in
theorem path_deriv (E : Matrix I J ℂ) (L : Matrix J I ℂ)
    (v : J → ℂ) (i j : I) (s : ℝ) :
    HasDerivAt (fun t => path E L v t i j)
      (slice E L (fun k => Complex.exp ((s : ℂ)*v k) * v k) i j) s := by
  simp only [path, entry]
  refine HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun (k : J) (t : ℝ) => E i k * Complex.exp ((t : ℂ) * v k) * L k j)
    (A' := fun k => E i k * (Complex.exp ((s : ℂ) * v k) * v k) * L k j) ?_
  intro k _
  exact ((entry_exp (v k) s).const_mul (E i k)).mul_const (L k j)

omit [Fintype I] in
theorem path_velocity {E : Matrix I J ℂ} {L : Matrix J I ℂ}
    (front : E*L = 1) (v : J → ℂ) {K : Set (Matrix I I ℂ)}
    (inside : ∀ t, path E L v t ∈ K) :
    IsVelocity (connectedComponentIn K 1) (slice E L v) := by
  have base : path E L v 0 = 1 := by
    simp only [path, slice, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      Matrix.diagonal_one, Matrix.mul_one, front]
  have cont : Continuous (path E L v) := by
    apply continuous_matrix
    intro i j
    exact continuous_iff_continuousAt.mpr fun s =>
      (path_deriv E L v i j s).continuousAt
  have im : Set.range (path E L v) ⊆ K := by
    rintro _ ⟨t,rfl⟩
    exact inside t
  refine ⟨path E L v,base,cont,?_,?_⟩
  · intro t
    exact (isPreconnected_range cont).subset_connectedComponentIn ⟨0,base⟩ im ⟨t,rfl⟩
  · intro i j
    simpa only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] using
      path_deriv E L v i j 0

end BHT4Block.Velocity
