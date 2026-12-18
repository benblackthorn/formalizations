module

public import ConductorDescent.Interval.Small.SeptetBaseSeven
public import ConductorDescent.SmallNorm.RatioTotals
import ConductorDescent.Interval.Small.Cancellation
import ConductorDescent.SmallNorm.InverseCounts

/-!
# Equal-label pairs counted in two ways
-/

public section

namespace ConductorDescent.Interval.Small.Septet

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}


/-- Ordered pairs of positions with the same mth power, including the diagonal. -/
@[expose]
noncomputable def score (m : ℕ) (A : G → ℂ) : ℕ := links m 1 (rowBag A) (rowBag A)

variable [Group G]

/-- Six shifts, paired by inversion. Each has the lower count or six more. -/
theorem possible_totals (hk : 0 < k) (n : Fintype.card G = 7) (l : IsRow k A) (r : IsRow k B)
    (v : ℕ) (counts : ∀ t ≠ 1, powerCount m 1 (rowBag (correctedList A B t)) = v ∨
      powerCount m 1 (rowBag (correctedList A B t)) = v + 6) :
    ∃ j : ℕ, j ≤ 3 ∧ score m A + score m B = 6 * v + 12 * j + 2 := by
  let C := fun t => powerCount m 1 (rowBag (correctedList A B t))
  let f := fun t => if t ≠ 1 ∧ C t = v + 6 then 1 else 0
  have zero : f 1 = 0 := by simp [f]
  have symm (t : G) : C t⁻¹ = C t := by
    simp only [C, corrected_count, products_inverse hk l, products_inverse hk r, inv_one]
  obtain ⟨j, total⟩ := even_inverse (by rw [n]; decide) f zero (fun t => by simp [f, symm])
  rw [← sum_erase_add _ f (mem_univ 1), zero, add_zero] at total
  have eq : ∑ t ∈ univ.erase 1, C t = ∑ t ∈ univ.erase 1, (v + 6 * f t) := by
    apply sum_congr rfl
    intro t ht
    have ne := (mem_erase.mp ht).1
    rcases counts t ne with h|h <;> simp [f, C, ne, h]
  have low := sum_le_card_nsmul (univ.erase 1) f 1 fun t _ => by dsimp [f]; split <;> decide
  rw [sum_add_distrib, ← mul_sum, total, sum_const, card_erase_of_mem (mem_univ _),
    card_univ, n, smul_eq_mul] at eq
  rw [card_erase_of_mem (mem_univ _), card_univ, n, smul_eq_mul, total] at low
  refine ⟨j, by omega, ?_⟩
  rw [score, score, ← base_total hk l r m]
  unfold C at eq
  omega

theorem sum_eight (hk : 0 < k) (n : Fintype.card G = 7) (l : IsRow k A) (r : IsRow k B)
    (eight : ∀ t ≠ 1, powerCount m 1 (rowBag (correctedList A B t)) = 8) :
    score m A + score m B = 50 := by
  rw [score, score, ← base_total hk l r m, sum_congr rfl
    (show ∀ t ∈ univ.erase 1, powerCount m 1 (rowBag (correctedList A B t)) = 8 from
      fun t ht => eight t (mem_erase.mp ht).1), sum_const, card_erase_of_mem (mem_univ _),
    card_univ, n, smul_eq_mul]

end ConductorDescent.Interval.Small.Septet
