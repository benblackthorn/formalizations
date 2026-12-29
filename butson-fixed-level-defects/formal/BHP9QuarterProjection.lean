module

public import BHP9QuarterMean
public import BHP9QuarterOrbit

import Mathlib.Tactic.Abel

public section

/- One right translation is enough. We construct the retraction directly,
   without asserting any distribution of components in a larger group. -/
noncomputable section
namespace BHP9.Packing.Quarter
open MeasureTheory

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- Average the first four translates of a projection by the generator. -/
def four (U P : Matrix Y Y ℂ) : Matrix Y Y ℂ :=
  (4 : ℂ)⁻¹ • (U^0 * P + U^1 * P + U^2 * P + U^3 * P)

theorem stays (U P : Matrix Y Y ℂ) (h : U^4 * P = P) : U * four U P = four U P := by
  have e (n : ℕ) : U * (U^n * P) = U^(n+1) * P := by rw [← mul_assoc,← pow_succ']
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  change U * (U^3 * P) = U^4 * P at e3
  rw [four,Matrix.mul_smul,mul_add,mul_add,mul_add,e0,e1,e2,e3,h,pow_zero,one_mul]
  congr 1
  abel

theorem powers (U : Matrix Y Y ℂ) (v : Y → ℂ) (h : U.mulVec v = v)
    (n : ℕ) : (U^n).mulVec v = v := by
  induction n with
  | zero => rw [pow_zero,Matrix.one_mulVec]
  | succ n ih => rw [pow_succ',← Matrix.mulVec_mulVec,ih,h]

theorem keeps (U P : Matrix Y Y ℂ) (v : Y → ℂ)
    (h : U.mulVec v = v) (k : P.mulVec v = v) : (four U P).mulVec v = v := by
  have e (n : ℕ) : (U^n * P).mulVec v = v := by
    rw [← Matrix.mulVec_mulVec,k,powers U v h]
  simp only [four,Matrix.smul_mulVec,Matrix.add_mulVec,e]
  funext i
  simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply]
  ring

variable {J G : Type} [Fintype J] [DecidableEq J] [Group G]
  {A : G →* Matrix J J ℂ} {g : G}
  {mCircle : MeasurableSpace Circle} [OpensMeasurableSpace Circle] [MeasurableMul Circle]
  (ν : Measure Circle) [IsProbabilityMeasure ν] [Measure.IsMulRightInvariant ν]

theorem rank (U : Matrix J J ℂ) (s : Orbit A g) (hs : Sizes s)
    (hx : star (A g) * A g = 1) (h4 : U^4 = A g)
    (D : Matrix J J ℂ →* Matrix Y Y ℂ) (cd : Continuous D)
    (V : Submodule ℂ (Y → ℂ)) (v : ∀ x, x ∈ V ↔ (D U).mulVec x = x) :
    (four (D U) (mean ν (fun z => D (s.wheel z)))).trace =
      (Module.finrank ℂ V : ℂ) := by
  let F := fun z => D (s.wheel z)
  have cf : Continuous F := cd.comp s.wheel_cont
  have e : (D U)^4 = D (A g) := by rw [← map_pow,h4]
  have t : (D U)^4 * mean ν F = mean ν F := by
    rw [e]
    refine translates ν (D (A g)) cf (Circle.exp s.angle) ?_
    intro z
    unfold F
    rw [← map_mul,s.wheel_step]
  apply retract
  · intro x
    apply (v _).mpr
    rw [Matrix.mulVec_mulVec,stays _ _ t]
  · intro x hx'
    have k := (v x).mp hx'
    refine keeps _ _ x k (vector ν cf x ?_)
    exact s.wheel_fixed hs hx D cd x (e ▸ powers _ x k 4)

/-- Moment of the normalized trace on the translate of the circle by the `k`th power. -/
@[expose] def residue (U : Matrix J J ℂ) (s : Orbit A g) (r k : ℕ) : ℂ :=
  ∫ z, ((U^k * s.wheel z).trace / 36)^r ∂ν

theorem formula (U : Matrix J J ℂ) (s : Orbit A g) (hs : Sizes s)
    (hx : star (A g) * A g = 1) (h4 : U^4 = A g)
    (D : Matrix J J ℂ →* Matrix Y Y ℂ) (cd : Continuous D)
    (V : Submodule ℂ (Y → ℂ)) (v : ∀ x, x ∈ V ↔ (D U).mulVec x = x)
    (r : ℕ) (tr : ∀ X, (D X).trace = X.trace ^ r) :
    (Module.finrank ℂ V : ℂ) / 36^r =
      (residue ν U s r 0 + residue ν U s r 1 +
        residue ν U s r 2 + residue ν U s r 3) / 4 := by
  let F := fun z => D (s.wheel z)
  have cf : Continuous F := cd.comp s.wheel_cont
  have one (k : ℕ) : ((D U)^k * mean ν F).trace / 36^r = residue ν U s r k := by
    have h : Continuous (fun z => (D U)^k * F z) := continuous_const.matrix_mul cf
    rw [before ν _ cf,trace ν h,residue]
    simp only [F,← map_pow,← map_mul,tr,div_pow,integral_div]
  rw [← rank ν U s hs hx h4 D cd V v,four,Matrix.trace_smul,smul_eq_mul,
    Matrix.trace_add,Matrix.trace_add,Matrix.trace_add,← one 0,← one 1,← one 2,← one 3]
  unfold F
  ring

end BHP9.Packing.Quarter
end
