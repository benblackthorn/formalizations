module

public import ConductorDescent.Interval.Small.ElevenLag
import ConductorDescent.SmallNorm.PowerMultiplicity

/-!
# A difference of two agreement counts that cancels a full prime cycle
-/

public section

namespace ConductorDescent.Interval.Small

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ}

variable {a b c d z : ℂ}

theorem kill_cycle (hk : 0 < k) (pp : p.Prime) (cop : p.Coprime q)
    (ha : a ∈ roots k) (z : ℂ) :
    p * powerCount q (z ^ q) (cycleBag p a) =
      powerCount (q * p) (z ^ (q * p)) (cycleBag p a) := by
  rw [count_coprime hk ha pp cop, count_full pp (dvd_mul_left _ _), ← pow_mul, ← pow_mul]
  split_ifs <;> simp_all [eq_comm]

private theorem kill_cross (hk : 0 < k) (pp : p.Prime) (cop : p.Coprime q)
    (ha : a ∈ roots k) (X : Multiset ℂ) :
    p * links q 1 X (cycleBag p a) = links (q * p) 1 X (cycleBag p a) := by
  induction X using Multiset.induction_on with
  | empty => simp [links]
  | cons x X ih =>
    rw [← Multiset.singleton_add, links_left, links_left, Nat.mul_add, ih]
    simp only [links, Multiset.map_singleton, Multiset.sum_singleton, div_one,
      kill_cycle hk pp cop ha]

private theorem cross_eq (q : ℕ) (X Y : Multiset ℂ) :
    links q 1 X Y = links q 1 Y X := by
  simpa using links_reverse (one_ne_zero : (1 : ℂ) ≠ 0) q X Y

theorem without_cycle (hk : 0 < k) (pp : p.Prime) (cop : p.Coprime q)
    (ha : a ∈ roots k) (X : Multiset ℂ) :
    p * links q 1 (cycleBag p a + X) (cycleBag p a + X) + links (q * p) 1 X X =
      links (q * p) 1 (cycleBag p a + X) (cycleBag p a + X) + p * links q 1 X X := by
  simp only [links_left, links_right, Nat.mul_add, kill_cross hk pp cop ha]
  rw [cross_eq q (cycleBag p a) X, cross_eq (q * p) (cycleBag p a) X, kill_cross hk pp cop ha]
  omega

theorem add_unit_links (q : ℕ) (X : Multiset ℂ) :
    links q 1 ({1} + X) ({1} + X) =
      1 + 2 * powerCount q 1 X + links q 1 X X := by
  rw [links_left, links_right, links_right, cross_eq q X {1}]
  simp only [links, Multiset.map_singleton, Multiset.sum_singleton, one_pow, div_one]
  have h : powerCount q 1 {1} = 1 := by simp [powerCount]
  rw [h]
  omega

theorem both_cancel (hk : 0 < k) (pp : p.Prime) (cop : p.Coprime q)
    (ha : a ∈ roots k) (hb : b ∈ roots k) (h : X = {1} + (cycleBag p a + cycleBag p b)) :
    p * links q 1 X X + 1 = links (q * p) 1 X X + p := by
  rw [h, add_comm ({1} : Multiset ℂ), add_assoc (cycleBag p a)]
  have single (m : ℕ) : links m 1 {1} {1} = 1 := by simp [links, powerCount]
  have fst := without_cycle hk pp cop ha (cycleBag p b + {1})
  have snd := without_cycle hk pp cop hb {1}
  rw [single, single, Nat.mul_one] at snd
  omega

variable [Group G]

private theorem at_one (hk : 0 < k) (row : IsRow k A) (m : ℕ) :
    powerCount m 1 (products 1 A) = Fintype.card G := by
  have u (x) : A x * star (A x) = 1 := by
    rw [star_eq_inv hk.ne' (row x), mul_inv_cancel₀ (letter_ne_zero hk.ne' (row x))]
  simp only [products, powerCount_row, mul_one, u, one_pow, ite_true, sum_const,
    card_univ, smul_eq_mul]

theorem base_total (hk : 0 < k) (l : IsRow k A) (r : IsRow k B) (m : ℕ) :
    (∑ t ∈ univ.erase 1, powerCount m 1 (rowBag (correctedList A B t))) + 2 =
      links m 1 (rowBag A) (rowBag A) + links m 1 (rowBag B) (rowBag B) := by
  let f := fun t => powerCount m 1 (rowBag (correctedList A B t))
  have total : ∑ t, f t =
      Fintype.card G * 2 + links m 1 (rowBag A) (rowBag A) + links m 1 (rowBag B) (rowBag B) := by
    simp only [f, corrected_count, sum_add_distrib, sum_const, card_univ, smul_eq_mul,
      links_total hk l one_ne_zero, links_total hk r one_ne_zero]
  rw [← sum_erase_add _ f (mem_univ 1), show f 1 = 2 + Fintype.card G + Fintype.card G by
    rw [show f 1 = _ from corrected_count m A B 1, at_one hk l, at_one hk r]] at total
  unfold f at total
  omega

end ConductorDescent.Interval.Small
