module

public import BHP6DitaQForce
import BHP6DitaReal

public section

noncomputable section

namespace BHP6.Dita.Rational
open Site
open Skew (assemble)

/-- Reconstruct the dephased rational array from real and imaginary parameters `g,h`. -/
def putQ (g h : ℚ) (z : Fin 4 → ℚ) : QVel :=
  let X := symGrid h z + skewGrid (assemble g z)
  Matrix.of fun i j => X i j - X i o - X o j

/-- Cast each of the four rational parameters to the reals. -/
def embed (z : Fin 4 → ℚ) : Fin 4 → ℝ := fun j => (z j : ℝ)

theorem lift_sym (h : ℚ) (z : Fin 4 → ℚ) :
    lift (symGrid h z) = symGrid (h : ℝ) (embed z) := by
  apply Matrix.ext
  intro i j
  cases i <;> cases j <;> simp [lift, symGrid, six, embed]

theorem lift_skew (g : ℚ) (z : Fin 4 → ℚ) :
    lift (skewGrid (assemble g z)) = skewGrid (assemble (g : ℝ) (embed z)) := by
  apply Matrix.ext
  intro i j
  cases i <;> cases j <;> simp [lift, skewGrid, six, assemble, embed]

theorem lift_put (g h : ℚ) (z : Fin 4 → ℚ) :
    lift (putQ g h z) =
      pin (symGrid (h : ℝ) (embed z) + skewGrid (assemble (g : ℝ) (embed z))) := by
  rw [← lift_sym, ← lift_skew]
  apply Matrix.ext
  intro i j
  simp [lift, putQ, pin]

theorem attains {c : ℂ} (hc : ‖c‖ = 1) (Y : QVel) (z : Fin 4 → ℚ)
    (eqn : lift Y = put c (embed z)) :
    ∃ X : ↥(RationalTangent c), select c X = z := by
  have mem : Y ∈ RationalTangent c := by
    rw [← lift_iff, eqn]
    exact tangent_put (norm_unit hc) _
  refine ⟨⟨Y,mem⟩, ?_⟩
  change readQ Y = z
  have t := congrArg extract eqn
  rw [lift_read, extract_put] at t
  funext j
  have e : (readQ Y j : ℝ) = (z j : ℝ) := congrFun t j
  exact_mod_cast e

theorem all_four {c : ℂ} (hc : ‖c‖ = 1) (hg : Gaussian c) :
    Function.Surjective (select c) := by
  obtain ⟨g,h,u,v⟩ := hg
  intro z
  apply attains hc (putQ g h z)
  unfold put
  rw [u, v, lift_put]

theorem first_always {c : ℂ} (hc : ‖c‖ = 1) (t : ℚ) :
    ∃ X : ↥(RationalTangent c), select c X = ![t,0,0,0] := by
  let z : Fin 4 → ℚ := ![t,0,0,0]
  have A : assemble (↑(0 : ℚ) : ℝ) (embed z) = assemble c.re (embed z) := by
    funext j
    cases j <;> simp [assemble, embed, z]
  have P : symGrid (↑(0 : ℚ) : ℝ) (embed z) = symGrid c.im (embed z) := by
    simp [symGrid, embed, z]
  apply attains hc (putQ 0 0 z) z
  unfold put
  rw [lift_put, A, P]

end BHP6.Dita.Rational
