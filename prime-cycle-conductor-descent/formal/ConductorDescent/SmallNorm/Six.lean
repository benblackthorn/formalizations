module

public import ConductorDescent.SmallNorm.ThirdRows
import ConductorDescent.SmallNorm.ShortCompletion
import ConductorDescent.SmallNorm.SingleTail
import ConductorDescent.SmallNorm.SixFifths
import ConductorDescent.SmallNorm.SixProduct
import ConductorDescent.SmallNorm.SixSevenths

/-!
# Vanishing rows at order six

Seventh-root marks are excluded by seventh-power projection. For
fifteenth-root marks the projected energy is twelve at fifth powers.
The five nonidentity lags would each contribute five, giving
twenty-five against the available excess of ten.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

universe u

variable {k : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

theorem exclude_six (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G = 6)
    (pair : (A, B) ∈ legendrePairs k G) (zero : rowSum A = 0)
    (first : Two k 3 3 (rowBag A)) : False := by
  classical
  obtain ⟨z, hz, D, marks, eq⟩ := short_completion ho pair zero
  have phased := phase_second ho.pos pair hz
  rcases marks with ⟨sd, S, part, rfl⟩ | ⟨dv, u, w, hu, hw, rfl⟩
  · exact six_sevenths ho least size phased first sd part eq
  obtain ⟨base, norm⟩ := six_fifths ho least size (B := phase z B) phased.2.1 dv hu hw eq
  have total := power_total ho.pos (A := A) (B := phase z B) phased.1 phased.2.1 5
  dsimp only at total
  rw [first.triangles (by decide), norm,
    sum_congr rfl (g := fun _ => (5 : ℂ))
      (fun t ht => six_product ho least size phased first base t (mem_erase.mp ht).1),
    sum_const, card_erase_of_mem (mem_univ _), card_univ, size] at total
  norm_num at total

/-- The single-cycle exclusion and the two projected-energy tests at six
leave no vanishing row through seven. -/
theorem nonzero_through_seven (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G ≤ 7)
    (pair : (A, B) ∈ legendrePairs k G) : rowSum A ≠ 0 := by
  intro zero
  rcases third_row ho least (by omega) pair zero with ⟨n, h⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
  · exact exclude_six ho least n pair zero h
  all_goals omega

end ConductorDescent.SmallNorm
