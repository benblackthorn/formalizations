module

public import BHP8PeakPhase
public import BHP8PeakClock
public import Mathlib.Algebra.BigOperators.Fin

public section

/- The conditional multiplier is produced by a sum over the actual ticks.
   No division by a component count is implicit in a rotation measure. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge

open BHP8.Peak

/-- Average of four sector values with their prescribed trace weights. -/
def gather (w v : Fin 4 → ℝ) : ℝ :=
  (w 0 * v 0 + w 1 * v 1 + w 2 * v 2 + w 3 * v 3) / 4

/-- Group the clock average by residue modulo four for every choice of sector values. -/
@[expose] def Fold {q : ℕ} [NeZero q] (h : 4 ∣ q) (T : Fin q → ℝ) (w : Fin 4 → ℝ) : Prop :=
  ∀ v : Fin 4 → ℝ, (∑ t : Fin q, T t * v (label h t)) / q = gather w v

theorem bare_fold : Fold (dvd_refl 4) (fun _ => 1) (fun _ => 1) := by
  intro v
  simp only [label_four, Fin.sum_univ_four, gather, one_mul]; norm_num

/-- Trace of the indicated Fourier power, equal to the number of annihilated residue pairs. -/
@[expose] def clockMass {q : ℕ} (t : Fin q) : ℝ := (q : ℝ) * Nat.gcd t.val q

theorem clock_fold {q : ℕ} [NeZero q] (h : 4 ∣ q) :
    Fold h clockMass (weight q) := by
  intro v
  have a (t : Fin q) (k : Fin 4) : t.val % 4 = k.val ↔ label h t = k :=
    ⟨fun hx => Fin.ext hx, fun hx => congrArg Fin.val hx⟩
  have e : (∑ t : Fin q, clockMass t * v (label h t)) =
      ∑ k : Fin 4, (∑ t : Fin q, if t.val % 4 = k.val then clockMass t else 0) * v k := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    simp [a, ite_mul]
  rw [e, Fin.sum_univ_four]
  unfold gather weight clockMass
  ring

/-- Circle trace divided by 36, with a separate formula for the identity sector. -/
@[expose] def circleKernel (k : Fin 4) (s : ℝ) : ℝ := if k = 0 then cap s else other s
/-- Two-rotation trace divided by 36, split by the finite sector. -/
@[expose] def spinKernel (k : Fin 4) (s t : ℝ) : ℝ :=
  if k = 0 then pair s t else if k = 2 then second s t else opposite s t

/-- Circle average of a single sector's normalized trace power. -/
@[expose] def circleValue (r : ℕ) (k : Fin 4) := avg fun s => circleKernel k s ^ r
/-- Joint rotation average of a single sector's normalized trace power. -/
@[expose] def spinValue (r : ℕ) (k : Fin 4) := duo fun s t => spinKernel k s t ^ r

theorem gather_circle (w : Fin 4 → ℝ) (r : ℕ) :
    gather w (circleValue r) = realIntegral w r := by
  simp [gather, circleValue, circleKernel, realIntegral, four, BHP8.Peak.first, cyclicTail]

theorem gather_spin (w : Fin 4 → ℝ) (r : ℕ) :
    gather w (spinValue r) = jointIntegral w r := by
  simp [gather, spinValue, spinKernel, jointIntegral, four, joint, oddTail, evenTail]

theorem circle_cont (k : Fin 4) : Continuous (circleKernel k) := by
  by_cases h : k = 0
  · unfold circleKernel cap
    simp only [ite_eq_left h]
    fun_prop
  · unfold circleKernel other
    simp only [ite_eq_right h]
    fun_prop

theorem spin_cont (k : Fin 4) :
    Continuous (fun p : ℝ × ℝ => spinKernel k p.1 p.2) := by
  by_cases h : k = 0
  · simp only [spinKernel, ite_eq_left h, pair]
    fun_prop
  by_cases e : k = 2
  · simp only [spinKernel, ite_eq_right h, ite_eq_left e, second]
    fun_prop
  · simp only [spinKernel, ite_eq_right h, ite_eq_right e, opposite]
    fun_prop

end Butson.EightMoment.PeakBridge
end
