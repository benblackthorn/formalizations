module

public import BHT4AngularDisplay
public import BHT4FourDensity

public section

/- Membership in the actual closed carrier is proved before taking any
   velocity. We use the closed-subgroup form of the same density proof. -/
namespace BHT4Block.Velocity

open BHP3CRT.Cubic.Quintic.Phases BHP3Rect.Spectrum BHP3Rect.Spectrum.Listed
open BHP3Rect (Site)

variable {E : Matrix Site Pack ℂ} {L : Matrix Pack Site ℂ}

theorem chart_one (front : E*L = 1) : slice E L (phase 1) = 1 := by
  have one : phase 1 = fun _ => 1 := by
    funext j
    unfold phase
    rw [Torus.Coord.one, Circle.coe_one]
  rw [slice,one,Matrix.diagonal_one,Matrix.mul_one,front]

theorem chart_mul (back : L*E = 1) (x y : Four) :
    slice E L (phase (x*y)) = slice E L (phase x) * slice E L (phase y) := by
  have prod : Matrix.diagonal (phase (x*y)) =
      Matrix.diagonal (phase x) * Matrix.diagonal (phase y) := by
    rw [Matrix.diagonal_mul_diagonal]
    refine congrArg (fun a : Pack → ℂ => Matrix.diagonal a) ?_
    funext j
    unfold phase
    rw [Torus.Coord.mul, Circle.coe_mul]
  simp only [slice,prod,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc L E, back, Matrix.one_mul]

theorem chart_continuous (E : Matrix Site Pack ℂ) (L : Matrix Pack Site ℂ) :
    Continuous (fun x => slice E L (phase x)) := by
  have ce : Continuous (fun _ : Four => E) := continuous_const
  have cl : Continuous (fun _ : Four => L) := continuous_const
  have cp : Continuous phase := continuous_pi
    (fun j => (pick (project (addressOf j))).cont.subtypeVal)
  exact (ce.matrix_mul cp.matrix_diagonal).matrix_mul cl

theorem entire {p : Four} (free : PowerFree p) (front : E*L = 1) (back : L*E = 1)
    {K : Set (Matrix Site Site ℂ)} (closed : IsClosed K)
    (mul : ∀ X ∈ K, ∀ Y ∈ K, X*Y ∈ K) (inv : ∀ X ∈ K, X⁻¹ ∈ K)
    (hit : slice E L (phase p) ∈ K) :
    ∀ x : Four, slice E L (phase x) ∈ K := by
  have invert (x : Four) : slice E L (phase (x⁻¹)) = (slice E L (phase x))⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    rw [← chart_mul back, mul_inv_cancel, chart_one front]
  let H : Subgroup Four := {
    carrier := {x | slice E L (phase x) ∈ K}
    one_mem' := by
      change slice E L (phase 1) ∈ K
      have h := mul _ hit _ (inv _ hit)
      rw [← invert p, ← chart_mul back, mul_inv_cancel] at h
      exact h
    mul_mem' := by
      intro x y hx hy
      change slice E L (phase (x*y)) ∈ K
      rw [chart_mul back]
      exact mul _ hx _ hy
    inv_mem' := by
      intro x hx
      change slice E L (phase (x⁻¹)) ∈ K
      rw [invert x]
      exact inv _ hx }
  have hc : IsClosed (H : Set Four) := closed.preimage (chart_continuous E L)
  have n : Density.Nonresonant p :=
    fun a b c d h => free a b c d 1 (by decide) (by rw [pow_one,h])
  have full := Density.no_proper n H hc hit
  intro x
  change x ∈ (H : Set Four)
  rw [full]; exact Set.mem_univ x

theorem travel (E : Matrix Site Pack ℂ) (L : Matrix Pack Site ℂ)
    (u : Angles) (t : ℝ) :
    path E L (frequency u) t = slice E L (phase (arc u t)) := by
  rw [phase_arc, path]

end BHT4Block.Velocity
