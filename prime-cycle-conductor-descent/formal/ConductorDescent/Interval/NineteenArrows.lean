module

public import ConductorDescent.Interval.NineteenHits
public import ConductorDescent.SmallNorm.RatioDirections

/-!
# Directed ratios on four vertices

Sum the triangle bound over the four triples. Every directed
edge occurs twice. At ratio one the relevant bound instead
counts ordered pairs with identical endpoint labels.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Boundary Finset SmallNorm Strict Time
open scoped Classical

universe u

variable {k p q r s m : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {P : Division k q s A} {Q : Division k p r B} {X Y : Multiset ℂ}
  {L : List ℕ} {t : G} {z w : ℂ}

/-- Directed pairs of distinct blocks supplying the given ratio. -/
@[expose]
noncomputable def arrows (a : Fin 4 → ℂ) (h : ℂ) : Finset (Fin 4 × Fin 4) :=
  (univ ×ˢ univ).filter fun ij => ij.1 ≠ ij.2 ∧ a ij.1 / a ij.2 = h

private noncomputable def edge (w x y : ℂ) : ℕ :=
  (if x / y = w then 1 else 0) + (if y / x = w then 1 else 0)

private theorem six_pairs (a : Fin 4 → ℂ) (w : ℂ) :
    (arrows a w).card =
      edge w (a 0) (a 1) + edge w (a 0) (a 2) + edge w (a 0) (a 3) +
      edge w (a 1) (a 2) + edge w (a 1) (a 3) + edge w (a 2) (a 3) := by
  rw [arrows, card_filter, sum_product]
  simp only [Fin.sum_univ_four]
  simp [edge]
  omega

private theorem triangle {x y z : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (good : NontrivialRatio w) : edge w x y + edge w x z + edge w y z ≤ 2 := by
  have bound := triangle_directions (m := 1) ![x,y,z] (by
    intro i
    fin_cases i
    exacts [hx,hy,hz]) good
  rw [directions, card_filter, sum_product] at bound
  simp only [Fin.sum_univ_succ] at bound
  simp [div_self hx, div_self hy, div_self hz, good.ne.symm] at bound
  unfold edge
  omega

theorem four_arrows (a : Fin 4 → ℂ) (nz : ∀ i, a i ≠ 0) (good : NontrivialRatio w) :
    (arrows a w).card ≤ 4 := by
  rw [six_pairs]
  have := triangle (nz 0) (nz 1) (nz 2) good
  have := triangle (nz 0) (nz 1) (nz 3) good
  have := triangle (nz 0) (nz 2) (nz 3) good
  have := triangle (nz 1) (nz 2) (nz 3) good
  omega

theorem seven_arrows (a : Fin 4 → ℂ) (nz : ∀ i, a i ≠ 0)
    (many : 7 ≤ (arrows a 1).card) : ∀ i, a i = a 0 := by
  have two (i j) : edge 1 (a i) (a j) = if a i = a j then 2 else 0 := by
    simp only [edge, div_eq_one_iff_eq (nz i), div_eq_one_iff_eq (nz j)]
    by_cases e : a i = a j
    · simp [e]
    simp [e,Ne.symm e]
  rw [six_pairs] at many
  simp only [two] at many
  have eq : a 1 = a 0 ∧ a 2 = a 0 ∧ a 3 = a 0 := by
    split_ifs at many <;> norm_num at many <;> grind
  intro i
  fin_cases i
  exacts [rfl,eq.1,eq.2.1,eq.2.2]

end ConductorDescent.Interval.Nineteen
