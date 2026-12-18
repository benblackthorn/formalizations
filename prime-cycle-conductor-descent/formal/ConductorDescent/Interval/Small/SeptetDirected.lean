module

public import ConductorDescent.Interval.Small.SeptetReflection

/-!
# Nine full crossings and three singleton crossings
-/

public section

namespace ConductorDescent.Interval.Small.Septet

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}


variable {a b z : ℂ}

theorem count_raise (r : ℕ) (z : ℂ) (X : Multiset ℂ) :
    powerCount 3 z X ≤ powerCount (3 * r) (z ^ r) X := by
  induction X using Multiset.induction_on with
  | empty => simp [powerCount]
  | cons x X ih =>
    rw [← Multiset.singleton_add, powerCount_add, powerCount_add]
    refine Nat.add_le_add ?_ ih
    simp only [powerCount, Multiset.map_singleton, Multiset.count_singleton, pow_mul]
    split <;> rename_i h
    · simp [h]
    exact Nat.zero_le _

theorem links_raise (r : ℕ) (z : ℂ) (X : Multiset ℂ) :
    links 3 z X X ≤ links (3 * r) (z ^ r) X X := by
  apply Multiset.sum_map_le_sum_map
  intro x _
  have h := count_raise r (x ^ 3 / z) X
  rwa [div_pow, ← pow_mul] at h

private theorem up {z : ℂ} (hz : z ^ r = a ^ (3 * r)) (na : a ^ (3 * r) ≠ 1) :
    z ≠ 1 := fun e => na (by rw [← hz,e,one_pow])

theorem split_count (hk : 0 < k) (ha : a ∈ roots k) (hb : b ∈ roots k)
    (eq : rowBag A = {1} + (cycleBag 3 a + cycleBag 3 b))
    (na : a ^ (3*r) ≠ 1) (ap : (a ^ (3*r)) ^ 5 = 1) (bm : b ^ (3*r) = 1)
    (off : Twelve (3*r) A B) (hz : z ^ r = a ^ (3*r)) :
    links 3 z (rowBag A) (rowBag A) + links 3 z (rowBag B) (rowBag B) =
      (if a ^ 3 = z then 3 else 0) + (if a ^ 3 / b ^ 3 = z then 9 else 0) := by
  have nz := pow_ne_zero (3*r) (letter_ne_zero hk.ne' ha)
  have nz' : z ≠ 0 := fun e => nz (by
    have pos : r ≠ 0 := by rintro rfl; simp at na
    rw [← hz, e, zero_pow pos])
  have counted := off _ ap na
  rw [directed_count hk (dvd_mul_right ..) ha hb eq nz na, bm, div_one, ite_eq_left rfl,
    ite_eq_left rfl] at counted
  have le := links_raise r z (rowBag B)
  rw [hz] at le
  have zero : links 3 z (rowBag B) (rowBag B) = 0 := by omega
  have inv : (a ^ 3)⁻¹ ≠ z := by
    intro e
    rw [← e, inv_pow, ← pow_mul] at hz
    exact inv_ne ap na hz.symm
  have ib : (b ^ 3)⁻¹ ≠ z := by
    intro e
    rw [← e, inv_pow, ← pow_mul, bm, inv_one] at hz
    exact na hz.symm
  have nb : b ^ 3 ≠ z := by
    intro e
    rw [← e, ← pow_mul, bm] at hz
    exact na hz.symm
  have back : b ^ 3 / a ^ 3 ≠ z := by
    intro e
    rw [← e, div_pow, ← pow_mul, ← pow_mul, bm, one_div] at hz
    exact inv_ne ap na hz.symm
  rw [zero, add_zero, directed_count hk (dvd_refl 3) ha hb eq nz' (up hz na),
    ite_eq_right inv, ite_eq_right ib, ite_eq_right nb, ite_eq_right back]
  omega

end ConductorDescent.Interval.Small.Septet
