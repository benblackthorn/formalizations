module

public import BHT10PrimeGram
public import BHT10PrimeBoard
public import BHLinearDephase

public section

/- The literal top/left site of the unpermuted block display. -/
noncomputable section

namespace BHT10

open Fourier Rational Butson.LinearDephase
open scoped ComplexConjugate

/-- Zero residue in the first block used to dephase the inversion matrix. -/
@[expose] def seedAnchor (p : ℕ) : Axis p := (false, 0)

variable {p : ℕ} [Fact p.Prime]

theorem stripe_real (r c : Axis p → ℝ) : stripe r c ∈ full p := by
  change tangent (stripe r c)
  intro i k h
  trans gram i k * ((r i : ℂ) - (r k : ℂ))
  · rw [row, gram, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    simp only [summand, stripe, Matrix.of_apply, Complex.ofReal_add]
    ring
  rw [seed_gram, ite_eq_right h, zero_mul]

theorem gauge_real (p : ℕ) [Fact p.Prime] : gauge (Axis p) ℝ ≤ full p := by
  intro X h
  change ∃ r c : Axis p → ℝ, X = stripe r c at h
  rcases h with ⟨r,c,rfl⟩
  exact stripe_real r c

theorem gauge_rational (p : ℕ) [Fact p.Prime] : gauge (Axis p) ℚ ≤ physical p := by
  intro X h
  change ∃ r c : Axis p → ℚ, X = stripe r c at h
  rcases h with ⟨r,c,rfl⟩
  change liftBoard (stripe r c) ∈ full p
  have e : liftBoard (stripe r c) =
      stripe (fun i => (r i : ℝ)) (fun j => (c j : ℝ)) := by
    apply Matrix.ext
    intro i j
    simp [liftBoard, stripe]
  rw [e]
  exact stripe_real _ _

/-- Real tangent dimension after fixing the first block's zero row and column. -/
@[expose] def realAnchor (p : ℕ) [Fact p.Prime] : ℕ :=
  Module.finrank ℝ ↥(full p ⊓ anchored ℝ (seedAnchor p))

/-- Rational tangent dimension after fixing the same row and column. -/
@[expose] def ratAnchor (p : ℕ) [Fact p.Prime] : ℕ :=
  Module.finrank ℚ ↥(physical p ⊓ anchored ℚ (seedAnchor p))

theorem real_remove (p : ℕ) [Fact p.Prime] :
    realAnchor p = Module.finrank ℝ (full p) - (4*p-1) := by
  let : Nonempty (Axis p) := ⟨seedAnchor p⟩
  have e := (tangent_finrank (seedAnchor p) (full p) (gauge_real p)).2
  rw [(inversion_BH p).1, show 2*(2*p) = 4*p by ring] at e
  exact e

theorem rat_remove (p : ℕ) [Fact p.Prime] :
    ratAnchor p = Module.finrank ℚ (physical p) - (4*p-1) := by
  let : Nonempty (Axis p) := ⟨seedAnchor p⟩
  have e := (tangent_finrank (seedAnchor p) (physical p) (gauge_rational p)).2
  rw [(inversion_BH p).1, show 2*(2*p) = 4*p by ring] at e
  exact e

end BHT10
