module

public import ConductorDescent.Interval.Small.SeventeenCost
import ConductorDescent.SmallNorm.PowerMultiplicity

/-!
# The minimum difference of agreement counts for a positive seventeen-site row
-/

public section

namespace ConductorDescent.Interval.Small

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ}

variable {a b c d z : ℂ}

private theorem cover_when_equal (h : rowBag A = {1} + (cycleBag 5 a + cycleBag 11 b))
    (eq : b ^ 55 = 1) : Cover 55 2 0 (rowBag A) := by
  apply cover_image
  refine (card_le_card (t := ({1, a ^ 55} : Finset ℂ)) ?_).trans
    ((card_insert_le _ _).trans (by simp))
  rw [h]
  intro v hv
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hv)
  simp only [mem_insert, mem_singleton]
  rcases Multiset.mem_add.mp hx with u | rest
  · exact .inl (by rw [Multiset.mem_singleton.mp u, one_pow])
  rcases Multiset.mem_add.mp rest with p | q
  · exact .inr (by rw [show 55 = 5 * 11 from rfl, pow_mul, pow_mul, cycle_power (by decide) p])
  have right : x ^ 55 = b ^ 55 := by
    rw [show 55 = 11 * 5 from rfl, pow_mul, pow_mul, cycle_power (by decide) q]
  exact .inl (right.trans eq)

theorem seventeen_energy (hk : 0 < k) (n : Fintype.card G = 17) (l : Double k 5 11 A) :
    let X := rowBag A
    (links 55 1 X X + 466 ≤ 5 * links 11 1 X X) ∧
      (¬ Cover 55 2 0 X → links 55 1 X X + 488 ≤ 5 * links 11 1 X X) := by
  obtain ⟨a, ha, b, hb, eq⟩ := l.plus (by omega)
  have high (m : ℕ) (dv : 11 ∣ m) :
      links m 1 (cycleBag 11 b + {1}) (cycleBag 11 b + {1}) =
        1 + 2 * (if b ^ m = 1 then 11 else 0) + 121 := by
    rw [add_comm (cycleBag 11 b), add_unit_links, count_full (by decide) dv,
      links_block (full_block (by decide) (letter_ne_zero hk.ne' hb)) dv,
      card_cycleBag, div_one, count_full (by decide) dv, ite_eq_left rfl]
  have gap := without_cycle hk (by decide : Nat.Prime 5) (by decide : Nat.Coprime 5 11)
    ha (cycleBag 11 b + {1})
  have dec : rowBag A = cycleBag 5 a + (cycleBag 11 b + {1}) := by rw [eq]; ac_rfl
  rw [← dec, show 11 * 5 = 55 from rfl, high 11 (by decide), high 55 (by decide)] at gap
  constructor
  · split_ifs at gap <;> omega
  intro no
  have ne : b ^ 55 ≠ 1 := fun h => no (cover_when_equal eq h)
  rw [ite_eq_right ne] at gap
  split_ifs at gap <;> omega

theorem separate_fives (hk : 0 < k) (n : Fintype.card G = 17)
    (l : Double k 5 11 A) (no : ¬ Cover 55 2 0 (rowBag A)) :
    ∃ S T : Finset G, Disjoint S T ∧ S.card = 5 ∧ T.card = 11 ∧ Block A 5 S ∧ Block A 11 T ∧
      ∀ x ∈ S, ∀ y ∈ T, A x ^ (5 * 11) ≠ A y ^ (5 * 11) := by
  obtain ⟨S, T, dis, u, v, _, _, _, all⟩ := l.blocks hk.ne'
  obtain ⟨s, t⟩ := all (by omega)
  refine ⟨S, T, dis, s, t, u, v, ?_⟩
  intro x hx y hy hit
  apply no
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (univ \ (S ∪ T)).card by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, card_union_of_disjoint dis]; omega)
  have eq : S ∪ T ∪ {w} = univ := eq_univ_of_card _ (by
    rw [card_union_of_disjoint (disjoint_singleton_right.mpr (mem_sdiff.mp hw).2),
      card_union_of_disjoint dis, card_singleton]; omega)
  refine cover_image ((card_le_card (t := ({A x ^ 55, A w ^ 55} : Finset ℂ)) ?_).trans
    ((card_insert_le _ _).trans (by simp)))
  intro z hz
  obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hz)
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hj
  simp only [mem_insert, mem_singleton]
  rcases mem_union.mp (show i ∈ S ∪ T ∪ {w} by rw [eq]; exact mem_univ i) with uv | h
  · rcases mem_union.mp uv with a | b
    · exact .inl (by rw [show 55 = 5 * 11 from rfl, pow_mul, pow_mul, u.2 i a x hx])
    refine .inl (Eq.trans ?_ hit.symm)
    change A i ^ 55 = A y ^ 55
    change A i ^ (11 * 5) = A y ^ (11 * 5)
    rw [pow_mul, pow_mul, v.2 i b y hy]
  exact .inr (by rw [mem_singleton.mp h])

end ConductorDescent.Interval.Small
