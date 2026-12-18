module

public import ConductorDescent.Statements.Families
import ConductorDescent.Interval.Parameters
import ConductorDescent.Interval.Test
import ConductorDescent.Boundary.Roots

/-!
# Changing the starting point on a circle

Rephase by a prime-alphabet parameter. This rotates every cycle of a fixed
height by the same letter, and every lag product of a fixed difference by
the same letter. Both tests therefore still pass with the original heights.
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u

variable {p : ℕ} {G : Type u} {P : OrderedRows G} {U : SiteHeights G} {z : ℂ}

private noncomputable def rotate_cycles (pp : p.Prime) (hz : z ∈ roots p) (a : Fin 3 → ℤ) :
    (Option (Fin 3) × ↥(roots p)) ≃ Option (Fin 3) × ↥(roots p) where
  toFun s := (s.1, ⟨s.2.val / z ^ s.1.elim 0 a, root_div s.2.2 (root_zpow hz _)⟩)
  invFun s := (s.1, ⟨s.2.val * z ^ s.1.elim 0 a, root_mul s.2.2 (root_zpow hz _)⟩)
  left_inv s := Prod.ext rfl (Subtype.ext (div_mul_cancel₀ s.2.val (zpow_ne_zero _
    (letter_ne_zero pp.ne_zero hz))))
  right_inv s := Prod.ext rfl (Subtype.ext (mul_div_cancel_right₀ s.2.val (zpow_ne_zero _
    (letter_ne_zero pp.ne_zero hz))))

private theorem rotate_row (pp : p.Prime) (hz : z ∈ roots p)
    {W : G → ℂ} {u : G → ℤ} {a : Fin 3 → ℤ} (h : CycleHeights p W u a) :
    CycleHeights p (fun x => W x * z ^ u x) u a := by
  obtain ⟨e, mark, he⟩ := h
  refine ⟨(rotate_cycles pp hz a).trans e, mark, ?_⟩
  have point (x : Option G) :
      completedRow (fun t => W t * z ^ u t) x = completedRow W x * z ^ x.elim 0 u := by
    cases x <;> simp [completedRow]
  intro i w
  let v : ↥(roots p) := ⟨w.val / z ^ i.elim 0 a, root_div w.2 (root_zpow hz _)⟩
  change completedRow _ (e (i, v)) = w.val ∧ (e (i, v)).elim 0 u = _
  rw [point, (he i v).1, (he i v).2]
  exact ⟨div_mul_cancel₀ _ (zpow_ne_zero _ (letter_ne_zero pp.ne_zero hz)), rfl⟩

/-- Two successive rephasings combine by multiplication. -/
theorem rephase_mul (P : OrderedRows G) (U : SiteHeights G) (z w : ℂ) :
    rephase (rephase P U z) U w = rephase P U (z * w) := by
  simp only [rephase, mul_zpow, mul_assoc]

/-- The set traced by a parametrization is unchanged by a shift of parameter. -/
theorem circle_shift (P : OrderedRows G) (U : SiteHeights G) (hz : ‖z‖ = 1) :
    circle (rephase P U z) U = circle P U := by
  ext Q
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨z * w, by change ‖z * w‖ = 1; rw [norm_mul, hz, one_mul]; exact hw,
      (rephase_mul P U z w).symm⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w / z, ?_, ?_⟩
    · change ‖w / z‖ = 1
      rw [norm_div, hz, div_one]
      exact hw
    · rw [rephase_mul, mul_div_cancel₀ _ (unit_ne_zero hz)]

variable [Group G] [Fintype G]

private theorem rotate_count (P : OrderedRows G) (U : SiteHeights G)
    (hz : ‖z‖ = 1) (t : G) (d : ℤ) (w : ℂ) :
    heightCount (rephase P U z) U t d w = heightCount P U t d (w / z ^ d) := by
  unfold heightCount
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, corrected_rephase P U t hz]
  refine and_congr_right fun hd => ?_
  rw [hd, eq_div_iff (zpow_ne_zero d (unit_ne_zero hz))]

/-- A prime-alphabet point already on the circle serves as a new starting
pair with the same height functions and the same image. -/
theorem restart (pp : p.Prime) (lo : 11 ≤ p) (n : Fintype.card G = 4 * p - 1)
    (h : (P, U) ∈ successfulAssignments p G) {Q : OrderedRows G}
    (hq : Q ∈ circle P U ∩ normalizedPairs p G) :
    (Q, U) ∈ successfulAssignments p G ∧ circle Q U = circle P U := by
  obtain ⟨⟨z, hz, rfl⟩, pair⟩ := hq
  have params := circle_parameters p p G (by omega) pp.pos dvd_rfl n P U (consecutive h)
  have letter := (params.2 z hz).mp pair
  obtain ⟨a, b, ha, hb, hab⟩ := h.2.1
  refine ⟨⟨pair, ⟨a, b, rotate_row pp letter ha, rotate_row pp letter hb, hab⟩, ?_⟩,
    circle_shift P U hz⟩
  intro t ht d w hw v hv
  rw [rotate_count P U hz, rotate_count P U hz]
  exact h.2.2 t ht d _ (root_div hw (root_zpow letter d)) _ (root_div hv (root_zpow letter d))

end ConductorDescent.Interval
