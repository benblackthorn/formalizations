module

public import BHP3OrderedCells

public import BHRowChartStatement

import BHRowChartRows
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-! Convert the real derivative to phase velocities entry by entry. On the
unit circle the component parallel to the position vanishes. Multiplying by
a fixed outer phase therefore leaves the angular velocity unchanged. -/

public section

noncomputable section

namespace BHRowChart

open Filter BHKarlsson BHT11Amplify
open BHPrintedPair.P8 (base)
open BHP3Rect.Numbered (rows)
open scoped Topology ComplexConjugate

private theorem phase_derivative {f : ℝ → ℂ} {z d : ℂ} (h : HasDerivAt f d 0)
    (hz : f 0 = z) (hu : ∀ᶠ t in 𝓝 0, f t * conj (f t) = 1) :
    d = Complex.I * z * ((d * conj z).im : ℂ) := by
  have unit := hu.self_of_nhds
  rw [hz] at unit
  have zero : HasDerivAt (f * (fun x => star (f x))) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : ℂ)).congr_of_eventuallyEq hu
  have e : d * conj (f 0) + f 0 * conj d = 0 := (h.mul h.star).unique zero
  rw [hz] at e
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

variable {F : Point → Seed}

/-- The angular derivative of the seed chart at the origin. -/
private def angular (F : Point → Seed) : Point →ₗ[ℝ] Matrix (Fin 6) (Fin 6) ℝ where
  toFun v := Matrix.of fun i j => (fderiv ℝ F 0 v i j * conj (base i j)).im
  map_add' v w := by
    apply Matrix.ext
    intro i j
    simp only [map_add, Matrix.of_apply, Pi.add_apply, add_mul, Complex.add_im,
      Matrix.add_apply]
  map_smul' a v := by
    apply Matrix.ext
    intro i j
    simp only [map_smul, Matrix.of_apply, Pi.smul_apply, smul_mul_assoc,
      Complex.smul_im, RingHom.id_apply, Matrix.smul_apply]

private theorem entry_derivative (hf : Chart false F) (v : Point) (i j : Fin 6) :
    HasDerivAt (fun t : ℝ => F (t • v) i j) (fderiv ℝ F 0 v i j) 0 := by
  have line : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
  have derivative : HasFDerivAt F (fderiv ℝ F 0) ((0 : ℝ) • v) := by
    rw [zero_smul]
    exact hf.2.1.differentiableAt.hasFDerivAt
  have whole := derivative.comp_hasDerivAt 0 line
  let p : Seed →L[ℝ] (Fin 6 → ℂ) := ContinuousLinearMap.proj i
  let q : (Fin 6 → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj j
  exact (q.comp p).hasFDerivAt.comp_hasDerivAt 0 whole

private theorem derivative_eq (hf : Chart false F) (v : Point) (i j : Fin 6) :
    fderiv ℝ F 0 v i j = Complex.I * base i j * (angular F v i j : ℂ) := by
  apply phase_derivative (entry_derivative hf v i j)
  · rw [zero_smul, hf.1]
  · have line : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
      have h : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
      simpa using h.tendsto 0
    filter_upwards [line.eventually hf.2.2.1] with t ht
    exact ht.1.1 i j

private theorem angular_injective (hf : Chart false F) : Function.Injective (angular F) := by
  intro v w h
  apply hf.2.2.2.2.1
  funext i j
  rw [derivative_eq hf, derivative_eq hf, h]

private theorem angular_tangent (hf : Chart false F) (v : Point) :
    angular F v ∈ BHPrintedPair.P8.atFirst Complex.ofRealHom base 0 := by
  apply And.left ((hf.2.2.2.2.2 _).mp ⟨v, ?_⟩)
  intro i j
  rw [← derivative_eq hf]
  exact entry_derivative hf v i j

variable {I : Type}

/-- Each parameter changes only the copy indexed by its own outer row. -/
def derivative (I : Type) (F : Point → Seed) : Parameters I →ₗ[ℝ] Array I ℝ where
  toFun v := copyRows (fun i => angular F (v i))
  map_add' v w := by
    apply Matrix.ext
    intro i j
    simp only [copyRows, Matrix.of_apply, Pi.add_apply, map_add, Matrix.add_apply]
  map_smul' a v := by
    apply Matrix.ext
    intro i j
    simp only [copyRows, Matrix.of_apply, Pi.smul_apply, map_smul, RingHom.id_apply,
      Matrix.smul_apply]

/-- Every outer copy can be read from its diagonal block. -/
theorem derivative_injective (hf : Chart false F) : Function.Injective (derivative I F) := by
  intro v w h
  funext i
  apply angular_injective hf
  apply Matrix.ext
  intro a b
  exact congrArg (fun X : Array I ℝ => X (i, a) (i, b)) h

/-- Along every parameter line the derivative gives the actual angular velocity. -/
theorem derivative_entry (K : Matrix I I ℂ) (hf : Chart false F) (v : Parameters I)
    (i j : Site I) : HasDerivAt (fun t : ℝ => family K F (t • v) i j)
      (Complex.I * product K base i j * ((derivative I F v) i j : ℂ)) 0 := by
  have e := (entry_derivative hf (v i.1) i.2 j.2).const_mul (K i.1 j.1)
  rw [derivative_eq hf] at e
  convert e using 1
  · rfl
  change Complex.I * (K i.1 j.1 * base i.2 j.2) * (angular F (v i.1) i.2 j.2 : ℂ) = _
  ring

/-- The angular image lies in the real tangent and in the dephased slice. -/
theorem derivative_range [Fintype I] [Nonempty I] {K : Matrix I I ℂ} (hK : hadamard K)
    (hf : Chart false F) :
    LinearMap.range (derivative I F) ≤ slice I ℝ ⊓ rows Complex.ofRealHom (product K base) := by
  rintro _ ⟨v, rfl⟩
  refine ⟨⟨fun _ _ _ _ _ => rfl, fun i a _ => (angular_tangent hf (v i)).2.1 a,
    fun i _ b => (angular_tangent hf (v i)).2.2 b⟩, ?_⟩
  exact (copy_tangent Complex.ofRealHom hK (fun i => angular F (v i))).mpr
    (fun i => (angular_tangent hf (v i)).1)

end BHRowChart

end
