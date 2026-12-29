module

public import BHC5PeakVelocity
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Neighborhoods

import BHC5SignedPower
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Constructions.SumProd

public section

/-! A single neighborhood for all directions, not a pointwise family
of eventually-valid radii. The determinant-one input is used precisely
where the power estimate is applied. -/

noncomputable section
open Filter Set
open scoped Topology
namespace Butson.SheetMeasure

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private theorem radial_power (B : Matrix ι ι ℂ) (s b : ℝ)
    (unit : Matrix.det (1 + (s : ℂ) • B) = 1)
    (room : s ^ 2 * b ≤ 1)
    (err : ‖detTail B (s : ℂ) / (Fintype.card ι : ℂ) - (b : ℂ)‖ ≤ b / 2)
    {r : ℕ} (hr : 0 < r) :
    ‖meanTrace (1 + (s : ℂ) • B) ^ r‖ ≤ Real.exp (-(b / 2) * ((r : ℝ) * s ^ 2)) := by
  let d : ℝ := (r : ℝ) * s ^ 2
  have rd : 0 ≤ d := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have small : d * b ≤ (r : ℝ) := by
    unfold d
    rw [mul_assoc]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left room (Nat.cast_nonneg r : 0 ≤ (r : ℝ))
  have eq : (r : ℂ) * (meanTrace (1 + (s : ℂ) • B) - 1) + ((d * b : ℝ) : ℂ) =
      -(d : ℂ) * (detTail B (s : ℂ) / (Fintype.card ι : ℂ) - (b : ℂ)) := by
    rw [meanTrace_deficit B _ unit]
    simp only [d, pow_two, Complex.ofReal_mul, Complex.ofReal_natCast]
    ring
  rw [show -(b / 2) * ((r : ℝ) * s ^ 2) = -(d * b) / 2 by unfold d; ring]
  apply power_envelope hr _ _ small
  rw [eq, Complex.norm_mul, norm_neg, Complex.norm_of_nonneg rd, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left err rd

theorem tail_tube {W : Type*} [TopologicalSpace W] {K : Set W} (compact : IsCompact K)
    (B : ℝ → W → Matrix ι ι ℂ) {b : ℝ} (hb : 0 < b)
    (joint : ∀ w ∈ K, ContinuousAt (fun p : ℝ × W => B p.1 p.2) (0, w))
    (initial : ∀ w ∈ K, (B 0 w).conjTranspose = -B 0 w ∧
      (B 0 w).trace = 0 ∧ curvature (B 0 w) = b) :
    ∃ u : Set ℝ, IsOpen u ∧ 0 ∈ u ∧ ∀ s ∈ u, ∀ w ∈ K, ∀ r : ℕ, 0 < r →
      Matrix.det (1 + (s : ℂ) • B s w) = 1 →
      ‖meanTrace (1 + (s : ℂ) • B s w) ^ r‖ ≤ Real.exp (-(b / 2) * ((r : ℝ) * s ^ 2)) := by
  let E := fun p : ℝ × W => detTail (B p.1 p.2) (p.1 : ℂ) / (Fintype.card ι : ℂ)
  let G := {p : ℝ × W | p.1 ^ 2 * b < 1 ∧ ‖E p - (b : ℂ)‖ < b / 2}
  have inside : ({(0 : ℝ)} : Set ℝ) ×ˢ K ⊆ interior G := by
    rintro ⟨s, w⟩ ⟨hs, hw⟩
    change s = 0 at hs
    subst s
    obtain ⟨skew, tr, curv⟩ := initial w hw
    have fst : Tendsto (fun p : ℝ × W => p.1) (𝓝 (0, w)) (𝓝 (0 : ℝ)) :=
      continuous_fst.tendsto _
    have cp : Tendsto (fun p : ℝ × W => (p.1 : ℂ)) (𝓝 (0, w)) (𝓝 0) := by
      simpa only [Complex.ofReal_zero, Function.comp_def] using
        (Complex.continuous_ofReal.tendsto 0).comp fst
    have small : Tendsto (fun p : ℝ × W => p.1 ^ 2 * b) (𝓝 (0, w)) (𝓝 0) := by
      simpa only [pow_two, mul_zero, zero_mul] using (fst.mul fst).mul_const b
    have at0 : Tendsto E (𝓝 (0, w))
        (𝓝 (detTail (B 0 w) 0 / (Fintype.card ι : ℂ))) :=
      ((continuous_detTail.tendsto (B 0 w, (0 : ℂ))).comp
        ((joint w hw).tendsto.prodMk_nhds cp)).div_const _
    rw [normalized_tail skew tr, curv] at at0
    have err : Tendsto (fun p => ‖E p - (b : ℂ)‖) (𝓝 (0, w)) (𝓝 0) := by
      simpa only [sub_self, norm_zero] using (at0.sub_const (b : ℂ)).norm
    apply mem_interior_iff_mem_nhds.mpr
    exact ((tendsto_order.mp small).2 _ zero_lt_one).and
      ((tendsto_order.mp err).2 _ (half_pos hb))
  obtain ⟨u, v, op, _, zero, cover, sub⟩ :=
    generalized_tube_lemma isCompact_singleton compact isOpen_interior inside
  refine ⟨u, op, zero rfl, ?_⟩
  intro s hs w hw r hr unit
  have good : (s, w) ∈ G := interior_subset (sub ⟨hs, cover hw⟩)
  exact radial_power (B s w) s b unit good.1.le good.2.le hr

end Butson.SheetMeasure
end
