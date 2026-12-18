module

public import ConductorDescent.Interval.Order22Letters
public import ConductorDescent.Interval.Order22Budget

/-!
# Counting the ratios in each row

For the edges to a singleton, count the two possible
orientations. For the edges between full blocks, count
one ordered pair at a time.
-/

public section

namespace ConductorDescent.Interval.Order22

universe u v

open Boundary Finset Time Strict
open scoped Classical

open SmallNorm

/-- Occurrences of an oriented ratio from or to the singleton. -/
@[expose]
noncomputable def starCount (X : Finset ℂ) (z : ℂ) : ℕ :=
  (if z ∈ X then 1 else 0) + if z⁻¹ ∈ X then 1 else 0

/-- Occurrences of a ratio in the square of the set of full labels. -/
@[expose]
noncomputable def square (X : Finset ℂ) (z : ℂ) : ℕ :=
  ∑ x ∈ X, ∑ y ∈ X, if x / y = z then 1 else 0

private def stars : Finset (Fin 4 × Fin 4) :=
  full.image (fun i => (i, 0)) ∪ full.image (fun i => (0, i))

variable {k : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {U : Table A} {V : Table B} {z : ℂ}

private theorem singleton_row (hk : k ≠ 0) (row : IsRow k A) (h : Apart U) (z : ℂ) :
    (∑ e ∈ stars, if U.value e.1 / U.value e.2 = z then 1 else 0) =
      starCount (letters U) z := by
  have d : Disjoint (full.image (fun i => (i, (0 : Fin 4))))
      (full.image (fun i => ((0 : Fin 4), i))) := by decide
  rw [stars, sum_union d, sum_image (fun i _ j _ e => Prod.mk.inj e |>.1),
    sum_image (fun i _ j _ e => Prod.mk.inj e |>.2), starCount,
    ← sum_ite_eq' (letters U) z (fun _ => 1),
    ← sum_ite_eq' (letters U) z⁻¹ (fun _ => 1), letters,
    sum_image (injective hk row h).injOn, sum_image (injective hk row h).injOn]
  apply congrArg₂ (· + ·) rfl
  apply sum_congr rfl
  intro i _
  simp only [relative, ← inv_eq_iff_eq_inv, inv_div]

private theorem full_row (hk : k ≠ 0) (row : IsRow k A) (h : Apart U) (ne : z ≠ 1) :
    (∑ e ∈ full.offDiag, if U.value e.1 / U.value e.2 = z then 1 else 0) =
      square (letters U) z := by
  have sub : full.offDiag ⊆ full ×ˢ full := by decide
  rw [sum_subset sub (fun e he he' => ?_), sum_product, square, letters,
    sum_image (injective hk row h).injOn]
  · apply sum_congr rfl
    intro i _
    rw [sum_image (injective hk row h).injOn]
    simp only [relative_ratio hk row U]
  · obtain ⟨u, v⟩ := mem_product.mp he
    have eq : e.1 = e.2 := by
      by_contra diff
      exact he' (mem_offDiag.mpr ⟨u, v, diff⟩)
    exact ite_eq_right (fun hit => ne (hit.symm.trans (by rw [eq, div_self (nz hk row U _)])))

theorem singleton_degrees (hk : k ≠ 0) (l : IsRow k A) (r : IsRow k B)
    (h : Apart U) (g : Apart V) (z : ℂ) :
    freq (edgeRatio U V) outer z = starCount (letters U) z + starCount (letters V) z := by
  rw [freq, card_filter, show outer = stars.disjSum stars by decide, sum_disjSum,
    ← singleton_row hk l h, ← singleton_row hk r g]
  rfl

theorem full_degrees (hk : k ≠ 0) (l : IsRow k A) (r : IsRow k B)
    (h : Apart U) (g : Apart V) (ne : z ≠ 1) :
    freq (edgeRatio U V) inner z = square (letters U) z + square (letters V) z := by
  rw [freq, card_filter, inner, sum_disjSum, ← full_row hk l h ne, ← full_row hk r g ne]
  rfl

end ConductorDescent.Interval.Order22
