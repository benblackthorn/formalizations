module

public import BHP8PeakFinite
public import Mathlib.Topology.Constructions.SumProd

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Support

public section

/- Push a continuous observable through a surjective compact projection.
   Average in the target on the right, translate at the source on the left. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge

open MeasureTheory

variable {G R : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G]
    [Group R] [TopologicalSpace R] [CompactSpace R] [ContinuousMul R]
    [MeasurableSpace R] [OpensMeasurableSpace R] [MeasurableMul R]
    (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
    (ν : Measure R) [IsProbabilityMeasure ν] [Measure.IsMulRightInvariant ν]

theorem one_coordinate (p : G →* R) (cp : Continuous p) (hp : Function.Surjective p)
    (f : R → ℝ) (cf : Continuous f) :
    (∫ g, f (p g) ∂μ) = ∫ x, f x ∂ν := by
  have l (x : R) : (∫ g, f (x * p g) ∂μ) = ∫ g, f (p g) ∂μ := by
    obtain ⟨a,h⟩ := hp x
    rw [← h]
    simp_rw [← map_mul]
    exact integral_mul_left_eq_self (μ := μ) (fun g => f (p g)) a
  have c : Continuous (Function.uncurry (fun (x : R) (g : G) => f (x * p g))) :=
    cf.comp (continuous_fst.mul (cp.comp continuous_snd))
  calc
    _ = ∫ x, ∫ g, f (x * p g) ∂μ ∂ν := by simp_rw [l]; simp [integral_const]
    _ = ∫ g, ∫ x, f (x * p g) ∂ν ∂μ :=
      integral_integral_swap_of_hasCompactSupport c (HasCompactSupport.of_compactSpace _)
    _ = _ := by simp_rw [integral_mul_right_eq_self (μ := ν) f]; simp [integral_const]

theorem two_coordinates (p : G →* (R × R)) (cp : Continuous p) (hp : Function.Surjective p)
    (f : R × R → ℝ) (cf : Continuous f) :
    (∫ g, f (p g) ∂μ) = ∫ x, ∫ y, f (x,y) ∂ν ∂ν := by
  let b : G →* R :=
    { toFun := fun g => (p g).2
      map_one' := congrArg Prod.snd (map_one p)
      map_mul' := fun x y => congrArg Prod.snd (map_mul p x y) }
  have cb : Continuous b := cp.snd
  have hb : Function.Surjective b := by
    intro y
    obtain ⟨g,h⟩ := hp (1,y)
    exact ⟨g,congrArg Prod.snd h⟩
  have l (x : R) : (∫ g, f (x * (p g).1,b g) ∂μ) = ∫ g, f (p g) ∂μ := by
    obtain ⟨a,ha⟩ := hp (x,1)
    have e (g : G) : (x * (p g).1,b g) = p (a*g) := by
      rw [map_mul,ha]
      exact Prod.ext rfl (one_mul (p g).2).symm
    simp_rw [e]
    exact integral_mul_left_eq_self (μ := μ) (fun g => f (p g)) a
  have r (g : G) :
      (∫ x, f (x * (p g).1,b g) ∂ν) = ∫ x, f (x,b g) ∂ν :=
    integral_mul_right_eq_self (μ := ν) (fun x => f (x,b g)) (p g).1
  have c1 : Continuous (Function.uncurry
      (fun (x : R) (g : G) => f (x * (p g).1,b g))) :=
    cf.comp ((continuous_fst.mul (cp.fst.comp continuous_snd)).prodMk
      (cb.comp continuous_snd))
  have c2 : Continuous (Function.uncurry (fun (g : G) (x : R) => f (x,b g))) :=
    cf.comp (continuous_snd.prodMk (cb.comp continuous_fst))
  have e (x : R) : (∫ g, f (x,b g) ∂μ) = ∫ y, f (x,y) ∂ν :=
    one_coordinate μ ν b cb hb (fun y => f (x,y))
      (cf.comp (continuous_const.prodMk continuous_id))
  calc
    _ = ∫ x, ∫ g, f (x * (p g).1,b g) ∂μ ∂ν := by simp_rw [l]; simp [integral_const]
    _ = ∫ g, ∫ x, f (x * (p g).1,b g) ∂ν ∂μ :=
      integral_integral_swap_of_hasCompactSupport c1 (HasCompactSupport.of_compactSpace _)
    _ = ∫ g, ∫ x, f (x,b g) ∂ν ∂μ := by simp_rw [r]
    _ = ∫ x, ∫ g, f (x,b g) ∂μ ∂ν :=
      integral_integral_swap_of_hasCompactSupport c2 (HasCompactSupport.of_compactSpace _)
    _ = _ := by simp_rw [e]

end Butson.EightMoment.PeakBridge
end
