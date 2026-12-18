module

public import ConductorDescent.SmallNorm.SingleTen
import ConductorDescent.SmallNorm.TripleCuts
import ConductorDescent.SmallNorm.PowerPartition
import ConductorDescent.Interval.PowerImages

/-!
# A single row cannot occupy exactly two fifteenth-root cosets

Each corrected lag consists of two triangles and one pentagon. Hence
the count at any specified fifteenth power is a sum of a subset of
3, 3 and 5. With just two cosets, the two opposite directions have
equal counts. They must both be empty or both have three terms.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten

open Boundary Finset ConductorDescent.Interval

universe u

variable {G : Type u} [Group G] [Fintype G] {k : ℕ} {B : G → ℂ} {a : ℂ} {t : G}

private def Allowed (n : ℕ) : Prop :=
  n = 0 ∨ n = 3 ∨ n = 5 ∨ n = 6 ∨ n = 8 ∨ n = 11

private theorem count_choices (single : LoneRow k B) (ne : t ≠ 1) (c : ℂ) :
    Allowed ((if c = (1 : ℂ) then 1 else 0) + powerCount 15 c (products t B)) := by
  have h : Allowed (powerCount 15 c (1 ::ₘ products t B)) := by
    obtain ⟨_, x, _, _, ⟨_, _, y, _, z, _, rfl⟩, eq⟩ := single.split ne
    rw [eq]
    simp only [Allowed, powerCount, Multiset.map_add, Multiset.count_add,
      cycle_repeat (by decide : Nat.Prime 3) (by decide : 3 ∣ 15),
      cycle_repeat (by decide : Nat.Prime 5) (by decide : 5 ∣ 15), Multiset.count_replicate]
    split_ifs <;> decide
  simpa only [powerCount, Multiset.map_cons, Multiset.count_cons, one_pow, add_comm] using h

private theorem direction (single : LoneRow k B) (nonzero : a ≠ 0) (diff : a ≠ 1)
    (root : a ^ k = 1) (cover : ∀ x, B x ^ 15 = 1 ∨ B x ^ 15 = a) (x y : G) :
    (B x * star (B y)) ^ 15 = a⁻¹ ↔ B x ^ 15 = 1 ∧ B y ^ 15 ≠ 1 := by
  have different : a ≠ a⁻¹ := by
    intro e
    have two : a ^ 2 = 1 := by
      rw [sq]
      exact (congrArg (· * a) e).trans (inv_mul_cancel₀ nonzero)
    exact diff (coprime_roots single.odd.coprime_two_left two root)
  rw [star_eq_inv single.odd.pos.ne' (single.row _), mul_pow, inv_pow]
  rcases cover x with h | h <;> rcases cover y with g | g <;>
    simp [h, g, diff, nonzero, different]

private theorem crosses (single : LoneRow k B) (ne : t ≠ 1) (nonzero : a ≠ 0)
    (diff : a ≠ 1) (root : a ^ k = 1) (cover : ∀ x, B x ^ 15 = 1 ∨ B x ^ 15 = a) :
    powerCount 15 a⁻¹ (products t B) = 0 ∨ powerCount 15 a⁻¹ (products t B) = 3 := by
  let hit := fun x : G => if B x ^ 15 = 1 then 1 else 0
  have point (x : G) :
      (if (B x * star (B (x * t))) ^ 15 = 1 then 1 else 0) +
      2 * (if (B x * star (B (x * t))) ^ 15 = a⁻¹ then 1 else 0) + hit (x * t) =
      1 + hit x := by
    simp only [direction single nonzero diff root cover]
    rw [star_eq_inv single.odd.pos.ne' (single.row _),
      ← div_eq_mul_inv, div_pow]
    simp only [div_eq_one_iff_eq (pow_ne_zero _ (letter_ne_zero single.odd.pos.ne' (single.row _)))]
    rcases cover x with h | h <;> rcases cover (x * t) with g | g <;>
      simp [hit, h, g, diff, Ne.symm diff]
  have sum := sum_congr (s₁ := univ) rfl (fun x _ => point x)
  have shift : (∑ x, hit (x * t)) = ∑ x, hit x := Equiv.sum_comp (Equiv.mulRight t) hit
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, shift, sum_add_distrib, sum_const,
    card_univ, single.size, smul_eq_mul, mul_one, Nat.add_right_cancel_iff] at sum
  have eq : powerCount 15 1 (products t B) + 2 * powerCount 15 a⁻¹ (products t B) = 10 := by
    rwa [products, powerCount_row, powerCount_row]
  have one := count_choices single ne 1
  have other := count_choices single ne a⁻¹
  rw [ite_eq_left rfl] at one
  rw [ite_eq_right (inv_ne_one.mpr diff), zero_add] at other
  unfold Allowed at one other
  omega

theorem LoneRow.two_labels (single : LoneRow k B)
    (hit : ∃ x, B x ^ 15 = 1) (cover : ∀ x, B x ^ 15 = 1 ∨ B x ^ 15 = a) :
    IsRow 15 B := by
  classical
  intro x
  change B x ^ 15 = 1
  by_contra miss
  have eq := (cover x).resolve_left miss
  have nz : a ≠ 0 := eq ▸ pow_ne_zero _ (letter_ne_zero single.odd.pos.ne' (single.row x))
  have diff : a ≠ 1 := eq ▸ miss
  have root : a ^ k = 1 := by rw [← eq]; exact letter_pow (single.row x)
  let S := univ.filter fun z => B z ^ 15 = 1
  have pos : 0 < S.card := by
    obtain ⟨y, hy⟩ := hit
    exact card_pos.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, hy⟩⟩
  have few : S.card < 10 := by
    rw [← single.size, ← card_univ]
    exact lt_of_le_of_ne (card_filter_le _ _) (fun e =>
      miss (card_filter_eq_iff.mp e x (mem_univ _)))
  apply no_triple_cuts single.size pos few
  intro t
  by_cases id : t = 1
  · left
    simp [leaving, id]
  have h : (leaving S t).card = powerCount 15 a⁻¹ (products t B) := by
    rw [leaving, products, powerCount_row, card_filter, sum_filter]
    refine sum_congr rfl fun y _ => ?_
    simp only [direction single nz diff root cover]
    simp [S, ite_and]
  rw [h]
  exact crosses single id nz diff root cover

end ConductorDescent.SmallNorm.Time.Ten
