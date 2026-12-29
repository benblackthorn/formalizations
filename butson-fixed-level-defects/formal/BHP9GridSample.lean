module

public import BHP9GridPaths
public import BHP9ClockBounds
public import BHP9ClockGauge
public import BHT1LiteralGroup

import BHP9GridLocal
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Basic

public section

/- Read the fifteen real directions in the stated (row,column) locations.
   The inverse certificate has columns indexed by the sampled coordinates. -/
noncomputable section
namespace BHP9.Packing
open Butson.SheetMeasure.Physical (Balanced)
open Butson.TensorScale.Literal

variable {J : Type}

/-- Select the real or imaginary coordinate as a continuous real linear functional. -/
private def takePart (im : Bool) : ℂ →L[ℝ] ℝ :=
  if im then Complex.imCLM else Complex.reCLM

private theorem part (p : Fin 15 → J × J) (im : Fin 15 → Bool)
    (X : Matrix J J ℂ) (k : Fin 15) :
    takePart (im k) (X (p k).1 (p k).2) = probes p im X k := by
  cases h : im k <;> simp [takePart, probes, h]

/-- Real matrix whose columns record the selected components of the tangent directions. -/
@[expose] def sample (Y : Fin 15 → Matrix J J ℂ) (p : Fin 15 → J × J) (im : Fin 15 → Bool) :
    Matrix (Fin 15) (Fin 15) ℝ :=
  Matrix.of fun k j => probes p im (Y j) k

theorem chart_derivative (X : Chart → Matrix J J ℂ)
    (Y : Fin 15 → Matrix J J ℂ) (p : Fin 15 → J × J) (im : Fin 15 → Bool)
    (h : ∀ a b, Jet (fun v => X v a b) (fun v => ∑ j, v j • Y j a b)) :
    ∃ L : Chart →L[ℝ] Chart,
      HasStrictFDerivAt (fun v => probes p im (X v)) L 0 ∧
        ∀ v, L v = (sample Y p im).mulVec v := by
  classical
  let D (k : Fin 15) := Classical.choose (h (p k).1 (p k).2)
  have hD (k : Fin 15) :
      HasStrictFDerivAt (fun v => X v (p k).1 (p k).2) (D k) 0 ∧
        ∀ v, D k v = ∑ j, v j • Y j (p k).1 (p k).2 :=
    Classical.choose_spec (h (p k).1 (p k).2)
  let R (k : Fin 15) := (takePart (im k)).comp (D k)
  refine ⟨ContinuousLinearMap.pi R, ?_, ?_⟩
  · have hd (k : Fin 15) : HasStrictFDerivAt (fun v => probes p im (X v) k) (R k) 0 := by
      have c : HasStrictFDerivAt (takePart (im k)) (takePart (im k))
          (X 0 (p k).1 (p k).2) := (takePart (im k)).hasStrictFDerivAt
      have e := c.comp (0 : Chart) (hD k).1
      simpa only [part] using e
    exact (hasStrictFDerivAt_pi (φ := fun k v => probes p im (X v) k) (φ' := R)).mpr hd
  · intro v
    funext k
    change takePart (im k) (D k v) = ∑ j, (sample Y p im) k j * v j
    rw [(hD k).2, map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_smul, smul_eq_mul, part, mul_comm]
    rfl

theorem joint_of_paths {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {H : Matrix I I ℂ} {ζ : ℂ} (six : Fintype.card I = 6)
    (hz : IsPrimitiveRoot ζ 12) (ht : ∀ i j, H i j ^ 12 = 1) (hb : Balanced H)
    (Y : Fin 15 → Matrix (I × I) (I × I) ℂ)
    (paths : ∀ k, Velocity (action H hz ht hb) (Y k))
    (p : Fin 15 → (I × I) × (I × I)) (im : Fin 15 → Bool)
    (Q : Matrix (Fin 15) (Fin 15) ℝ) (right : sample Y p im * Q = 1) :
    Clock.Upper (Clock.jointDim H) := by
  obtain ⟨φ,_,hφ⟩ := product_paths (action H hz ht hb) Y paths Finset.univ
  obtain ⟨L,hL,d⟩ := chart_derivative (fun v => action H hz ht hb (φ v)) Y p im hφ
  refine joint_of_derivative six hz ht hb p im φ L hL ?_
  apply top_unique
  intro y _
  refine ⟨Q.mulVec y, ?_⟩
  change L (Q.mulVec y) = y
  rw [d, Matrix.mulVec_mulVec, right, Matrix.one_mulVec]

end BHP9.Packing
end
