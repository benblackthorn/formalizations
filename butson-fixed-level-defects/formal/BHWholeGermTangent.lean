module

public import BHWholeGermSystem
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Inject the kernel of the ambient differential into the previously counted
space of dephased angular variations. The imaginary part reads the velocity
of each entry because its radial component vanishes. -/

public section

noncomputable section
namespace BHWholeGerm

open BHPrintedPair.P8 (base atFirst)
open scoped ComplexConjugate

/-- Ambient velocities that preserve the constraints to first order. -/
abbrev kernel : Submodule ℝ Seed :=
  LinearMap.ker (fderiv ℝ equations base).toLinearMap

private def phase : Seed →ₗ[ℝ] Matrix (Fin 6) (Fin 6) ℝ where
  toFun X := Matrix.of fun i j => (X i j * conj (base i j)).im
  map_add' X Y := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.of_apply, Pi.add_apply, add_mul, Complex.add_im, Matrix.add_apply]
  map_smul' a X := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.of_apply, Pi.smul_apply, smul_mul_assoc, Complex.smul_im,
      RingHom.id_apply, Matrix.smul_apply]

private theorem recover_entry {z d : ℂ} (unit : z * conj z = 1)
    (e : d * conj z + z * conj d = 0) :
    d = Complex.I * z * ((d * conj z).im : ℂ) := by
  have real : (d * conj z).re = 0 := by
    have emp : d * conj z + conj (d * conj z) = 0 := by
      rw [map_mul, starRingEnd_self_apply, mul_comm (conj d), e]
    have r := congrArg Complex.re emp
    rw [Complex.add_re, Complex.conj_re, Complex.zero_re, ← two_mul] at r
    exact (mul_eq_zero.mp r).resolve_left two_ne_zero
  have imag : d * conj z = Complex.I * ((d * conj z).im : ℂ) := by
    apply Complex.ext <;> simp [real]
  calc
    d = z * (d * conj z) := by rw [mul_left_comm, unit, mul_one]
    _ = _ := by
      conv_lhs => rw [imag]
      ring

private theorem recover (hb : Solution base) (X : kernel) (i j : Fin 6) :
    X.val i j = Complex.I * base i j * (phase X.val i j : ℂ) :=
  recover_entry (hb.1.1 i j) ((kernel_equations X.val X.property).1 i j)

private theorem phase_tangent (hb : Solution base) (X : kernel) :
    phase X.val ∈ atFirst Complex.ofRealHom base 0 := by
  obtain ⟨_, gram, col, row⟩ := kernel_equations X.val X.property
  refine ⟨?_, ?_, ?_⟩
  · intro i k _
    refine (mul_eq_zero.mp ?_).resolve_left Complex.I_ne_zero
    rw [Finset.mul_sum]
    refine Eq.trans ?_ (gram i k)
    apply Finset.sum_congr rfl
    intro j _
    change Complex.I * (base i j * conj (base k j) *
      ((phase X.val i j : ℂ) - (phase X.val k j : ℂ))) = _
    rw [recover hb X i j, recover hb X k j, map_mul, map_mul,
      Complex.conj_I, Complex.conj_ofReal]
    ring
  · intro i
    simp [phase, col]
  · intro j
    simp [phase, row]

/-- The real dimension of the ambient kernel is at most the phase tangent count. -/
theorem kernel_bound (count : tangentCount) (hb : Solution base) :
    Module.finrank ℝ ↥kernel ≤ 4 := by
  let W := Submodule.span ℝ (atFirst Complex.ofRealHom base 0)
  let e : kernel →ₗ[ℝ] W := (phase.comp kernel.subtype).codRestrict W fun X =>
    Submodule.subset_span (phase_tangent hb X)
  have inj : Function.Injective e := by
    intro X Y eq
    have same : phase X.val = phase Y.val := congrArg Subtype.val eq
    apply Subtype.ext
    funext i j
    rw [recover hb X, recover hb Y, same]
  exact (LinearMap.finrank_le_finrank_of_injective inj).trans_eq count

end BHWholeGerm
end
