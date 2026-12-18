module

public import ConductorDescent.Interval.Small.SeptetMinority

/-!
# Counting directed ratios between triangles
-/

public section

namespace ConductorDescent.Interval.Small.Septet

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}


variable {a b z : ℂ}

theorem directed_count (hk : 0 < k) (tm : 3 ∣ m) (ha : a ∈ roots k) (hb : b ∈ roots k)
    (eq : rowBag A = {1} + (cycleBag 3 a + cycleBag 3 b)) (nz : z ≠ 0) (ne : z ≠ 1) :
    links m z (rowBag A) (rowBag A) =
      (if (a ^ m)⁻¹ = z then 3 else 0) + (if (b ^ m)⁻¹ = z then 3 else 0) +
      (if a ^ m = z then 3 else 0) + (if b ^ m = z then 3 else 0) +
      (if a ^ m / b ^ m = z then 9 else 0) + (if b ^ m / a ^ m = z then 9 else 0) := by
  have na := pow_ne_zero m (letter_ne_zero hk.ne' ha)
  have nb := pow_ne_zero m (letter_ne_zero hk.ne' hb)
  have test {y : ℂ} (ny : y ≠ 0) (x : ℂ) : y = x / z ↔ x / y = z := by
    rw [eq_comm,div_eq_iff nz,div_eq_iff ny,mul_comm y]
  rw [eq, links_left, links_left, links_block (full_block (by decide)
    (letter_ne_zero hk.ne' ha)) tm, links_block (full_block (by decide)
    (letter_ne_zero hk.ne' hb)) tm, card_cycleBag, card_cycleBag, ← eq]
  have one : links m z {1} (rowBag A) = powerCount m (1 / z) (rowBag A) := by simp [links]
  rw [one]
  simp only [positive_counts tm eq, test one_ne_zero, test na, test nb]
  simp only [div_self na, div_self nb, div_one, one_div, ite_eq_right ne.symm]
  split_ifs <;> omega

theorem Five.nine (n : Fintype.card G = 7) (pow : ∀ x, (A x ^ m) ^ 5 = 1)
    (h : Five m A) (zp : z ^ 5 = 1) (ne : z ≠ 1) :
    links m z (rowBag A) (rowBag A) = 9 := by
  have nz : z ≠ 0 := by rintro rfl; norm_num at zp
  have one := h z zp
  rw [ite_eq_right ne, powerCount_row] at one
  have val (x : G) :
      powerCount m (A x ^ m / z) (rowBag A) = 1 + 2 * (if A x ^ m = z then 1 else 0) := by
    rw [h _ (by rw [div_pow, pow, zp, div_one])]
    simp only [div_eq_one_iff_eq nz]
    split <;> decide
  rw [links, rowBag, Multiset.map_map]
  change (∑ x, powerCount m (A x ^ m / z) (rowBag A)) = 9
  simp only [val, sum_add_distrib, ← mul_sum, one, sum_const, card_univ, n, smul_eq_mul]
  decide

variable [Group G]

theorem twelve (hk : 0 < k) (n : Fintype.card G = 7) (l : IsRow k A) (r : IsRow k B)
    (h : Pattern k 5 A B) (lay : Layer 5 m A B) (pm : ¬5 ∣ m)
    (eight : ∀ t ≠ 1, powerCount m 1 (rowBag (correctedList A B t)) = 8)
    (zp : z ^ 5 = 1) (ne : z ≠ 1) :
    links m z (rowBag A) (rowBag A) + links m z (rowBag B) (rowBag B) = 12 := by
  have nz : z ≠ 0 := by rintro rfl; norm_num at zp
  have all (t : G) (nt : t ≠ 1) := away_five hk lay pm (eight t nt) (h t nt) ne zp
  rw [← count_nonidentity hk l r nz ne, sum_congr rfl (fun t ht => all t (mem_erase.mp ht).1),
    sum_const, card_erase_of_mem (mem_univ _), card_univ, n, smul_eq_mul]

end ConductorDescent.Interval.Small.Septet
