module

public import ConductorDescent.Applications.Tilting
public import ConductorDescent.Applications.RowAngles
public import ConductorDescent.Statements.Cycles
import Mathlib.Analysis.Complex.Basic

/-!
# Moving pentagons without changing the partitions

A factor constant on the fifth-power labels rotates whole pentagons.
For a product of two letters the factor is constant because equal
quotients of the labels give the same difference of compatible angles.
-/

public section

namespace ConductorDescent

variable {ι : Type*} {r : ℕ}

/-- Multiply the occurrences of each pentagon by a common unit phase. -/
theorem move_cycles {W : ι → ℂ} (hw : SplitsIntoCycles r 5 W)
    (P : ι → ℂ) (hn : ∀ x, ‖P x‖ = 1)
    (hp : ∀ x y, W x ^ 5 = W y ^ 5 → P x = P y) :
    SplitsIntoCycles r 5 (fun x => P x * W x) := by
  obtain ⟨c, hc, e, he⟩ := hw
  let one : ↥(roots 5) := ⟨1, one_pow _⟩
  refine ⟨fun i => P (e (i, one)) * c i, ?_, e, ?_⟩
  · intro i
    rw [norm_mul, hn, hc, one_mul]
  · intro i z
    have hz (a : ↥(roots 5)) : W (e (i, a)) ^ 5 = c i ^ 5 := by
      rw [he, mul_pow, show (a : ℂ) ^ 5 = 1 from a.property, mul_one]
    dsimp only
    rw [hp _ (e (i, one)) ((hz z).trans (hz one).symm), he, mul_assoc]

variable {S T : Finset ℂ} {d : ℕ} {h : ℂ → ℝ}

/-- Applying the tilt to all the letters of a list preserves any given
partition into pentagons. -/
theorem tilt_cycles {W : ι → ℂ} (hw : SplitsIntoCycles r 5 W) (h : ℂ → ℝ) (t : ℝ) :
    SplitsIntoCycles r 5 (tiltRow 5 h t W) := by
  let P (x : ι) := turn (t * h (W x ^ 5))
  have he : tiltRow 5 h t W = fun x => P x * W x := funext fun x => mul_comm _ _
  rw [he]
  refine move_cycles hw P (fun _ => norm_turn _) ?_
  intro x y he
  unfold P
  rw [he]

/-- The corresponding assertion for products uses compatible lifts
to keep the factor constant within each pentagon. -/
theorem tilt_product_cycles (ha : RowAngles S T d h) (t : ℝ) {U V : ι → ℂ}
    (hn : ∀ x, ‖U x‖ = 1) (hm : ∀ x, ‖V x‖ = 1)
    (hu : ∀ x, Within S T (U x ^ 5) (V x ^ 5))
    (hw : SplitsIntoCycles r 5 (fun x => U x * star (V x))) :
    SplitsIntoCycles r 5 (fun x => tilt 5 h t (U x) * star (tilt 5 h t (V x))) := by
  simp_rw [tilt_product]
  apply move_cycles hw _ (fun _ => norm_turn _)
  intro x y he
  rw [product_label _ _ _ (hm x), product_label _ _ _ (hm y)] at he
  rw [ha.differences (hu x) (hu y)
    (by rw [norm_pow, hn, one_pow]) (by rw [norm_pow, hm, one_pow])
    (by rw [norm_pow, hn, one_pow]) (by rw [norm_pow, hm, one_pow]) he]

end ConductorDescent
