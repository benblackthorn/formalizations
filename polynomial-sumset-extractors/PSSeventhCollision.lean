module

public import PolynomialSums
import PSCubicProofsFeatures
import PSFourier
import PSSeventhBias
import PSSeventhDegree
import PSSeventhEnergy
import PSSeventhError
import PSSeventhLabels
import PSSeventhPairs
import PSSeventhRadical
import PSSeventhRank
import PSSeventhSquare

/-! A collision bound for the explicit cubic, independent of approximate duality. -/

public section
noncomputable section
open Classical
namespace PolynomialSums
open Seventh

private theorem weighted_collision {n R : ℕ} (f : Coeff n 3) (h : SmallRadical (eval f))
    (p q : Law n) (H : V n → V n → F) (hH : TableRankAtMost R H)
    (L : V n →ₗ[F] V n →ₗ[F] F) (u v : V n → ℂ)
    (hu : ∀ x, ‖u x‖ ≤ 1) (hv : ∀ y, ‖v y‖ ≤ 1) :
    weightedBias p q u v (fun x y => eval f (x + y) + H x y + L x y) ^ 2 ≤
      Real.sqrt (17 * (2 : ℝ) ^ (n + R) * (∑ x, p.mass x ^ 2) * (∑ y, q.mass y ^ 2) ^ 2) +
      Real.sqrt ((2 : ℝ) ^ (n / 2 + 2) * ∑ x, p.mass x ^ 2) := by
  obtain ⟨a, b, P, Q, hm⟩ := cubic_blocks f L
  obtain ⟨A, B, hAB⟩ := hH
  let φ := fun x => Fin.append x (P x)
  let ψ := fun y => Fin.append (Q y) y
  have graph (x y : V n) : eval f (x + y) + H x y + L x y =
      a x + b y + φ x ⬝ᵥ ψ y + A x ⬝ᵥ B y := by
    rw [add_right_comm, hm, hAB]
    simp only [φ, ψ, dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  obtain ⟨d, hd, square⟩ := square_columns p q u v hu hv _ a b φ ψ A B graph
  let Z := fun i : V n × V n => ψ i.1 + ψ i.2
  let W := fun i : V n × V n => B i.1 + B i.2
  let w := fun i : V n × V n => q.mass i.1 * q.mass i.2
  let D (i j : V n × V n) := if Z i = Z j then w i * w j else 0
  have hw (i) : 0 ≤ w i := mul_nonneg (q.nonneg _) (q.nonneg _)
  have ht : ∑ i, w i = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [w, ← Finset.mul_sum, q.total, mul_one]
  have hD (i j) : 0 ≤ D i j := by
    unfold D
    split
    · exact mul_nonneg (hw _) (hw _)
    · exact le_rfl
  have hφ := graph_character (derivative_bound h) hm
  refine square.trans ((labelled_sum p W w hw ht D hD
    (fun x i => d i * (bitSign (φ x ⬝ᵥ Z i) : ℂ))
    (fun x z => (bitSign (A x ⬝ᵥ z) : ℂ)) (fun _ _ => norm_bitSign _)
    (fun S => character_energy S φ hφ Z w d hd)).trans ?_)
  apply add_le_add_left
  apply Real.sqrt_le_sqrt
  have hpair : ∑ i, ∑ j, D i j ≤ 17 * (∑ y, q.mass y ^ 2) ^ 2 := pair_energy h hm q
  refine le_trans (mul_le_mul_of_nonneg_left hpair ?_) (le_of_eq (by ring))
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Two copies of the column graph suffice to absorb the binary rank budget. -/
theorem seventh_collision_of_reveal (reveal : BiasRevealed) : SeventhCollision := by
  intro n R K _ _ e T hT p q H hH L g c d
  obtain ⟨f, hf⟩ := degree_three e T
  have he := funext hf
  have h : SmallRadical (eval f) := by
    rw [he]
    exact seventh_radical e T hT
  have bound : ∀ u v : V n → ℂ, (∀ x, ‖u x‖ ≤ 1) → (∀ y, ‖v y‖ ≤ 1) →
      weightedBias p q u v g ^ 2 ≤
        Real.sqrt (17 * (2 : ℝ) ^ (n + R) * c * d ^ 2) +
        Real.sqrt ((2 : ℝ) ^ (n / 2 + 2) * c) := by
    intro u v hu hv
    simpa only [g, c, d, hf] using weighted_collision f h p q H hH L u v hu hv
  exact ⟨bound, fun _ hr hk hp hq => collision_joint reveal p q g bound hr hk hp hq⟩

end PolynomialSums
