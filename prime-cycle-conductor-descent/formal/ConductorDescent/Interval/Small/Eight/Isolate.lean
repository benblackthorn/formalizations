module

public import ConductorDescent.Interval.Small.Eight.Lags
import ConductorDescent.SmallNorm.CosetPowers

/-!
# Counting products in one nonidentity coset
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}


theorem lengths (ho : Odd k) (cy : Cycles k X) :
    X.card = 0 ∨ X.card = 3 ∨ 5 ≤ X.card := by
  induction cy with
  | nil => exact .inl rfl
  | @cons q a qp qd ha Y _ ih =>
    rw [Multiset.card_add,card_cycleBag]
    have od := Odd.of_dvd_nat ho qd
    have lo := odd_ge_three qp od
    obtain ⟨m,hm⟩ := od
    omega

theorem scaled (X : Multiset ℂ) (a : ℂ) :
    (powerImage 105 (X.map (fun z => z / a))).card ≤ (powerImage 105 X).card := by
  suffices powerImage 105 (X.map (fun z => z / a)) ⊆
      (powerImage 105 X).image (fun z => z / a ^ 105) from
    (card_le_card this).trans card_image_le
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hx)
  obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hy
  exact mem_image.mpr ⟨_,Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ hz),
    (div_pow z a 105).symm⟩

theorem selected (nz : a ≠ 0) (X : Multiset ℂ) :
    let Y := X.map (fun z => z / a)
    (Y.filter (fun z => z ^ 105 = 1)).card = powerCount 105 (a ^ 105) X ∧
    (Y.filter (fun z => z ^ 105 = 1)).sum =
      (Y.map (fun z => if z ^ 105 = 1 then z else 0)).sum := by
  induction X using Multiset.induction_on with
  | empty => simp [powerCount]
  | cons x X ih =>
    have iff : (x / a) ^ 105 = 1 ↔ x ^ 105 = a ^ 105 := by
      rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ nz)]
    by_cases eq : x ^ 105 = a ^ 105
    · simp [iff.mpr eq,eq,powerCount] at ih ⊢
      exact ih
    · simp [mt iff.mp eq,powerCount,Ne.symm eq] at ih ⊢
      exact ih

theorem allowed (ho : Odd k) (least : 3 = k.minFac) (legal : AllLetters k X)
    (van : X.sum = 0) (cap : (powerImage 105 X).card ≤ 9) (ha : a ∈ roots k) :
    let n := powerCount 105 (a ^ 105) X
    n = 0 ∨ n = 3 ∨ 5 ≤ n := by
  let Y := X.map (fun z => z / a)
  have good : AllLetters k Y := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hy
    rw [div_eq_mul_inv,← star_eq_inv ho.pos.ne' ha]
    exact letter_product_star (legal _ hz) ha
  have zero : Y.sum = 0 := by
    simp [Y,div_eq_mul_inv,Multiset.sum_map_mul_right,van]
  have low := base_coset_zero ho good zero ((scaled X a).trans cap)
  have eq := selected (letter_ne_zero ho.pos.ne' ha) X
  dsimp only
  rw [← eq.1]
  by_cases small : (Y.filter fun z => z ^ 105 = 1).card ≤ 4
  · apply lengths ho
    exact short_zero_cycles ho least _ (fun z h => good z (Multiset.mem_filter.mp h).1)
      (small.trans (by decide)) (eq.2.trans low)
  exact .inr (.inr (Nat.lt_of_not_ge small))

end ConductorDescent.Interval.Small.EightSites
