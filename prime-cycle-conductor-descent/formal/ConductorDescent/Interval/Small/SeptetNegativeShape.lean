module

import ConductorDescent.Basic.ListIdentities
public import ConductorDescent.Interval.Small.SeptetPositiveShape
import ConductorDescent.Interval.AssemblyBags
import ConductorDescent.Interval.Small.Cancellation

/-!
# The triangle in a negative row
-/

public section

namespace ConductorDescent.Interval.Small.Septet

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}


variable {a b z : ℂ}

/-- The three copies of label one and a single copy of each other fifth root. -/
@[expose]
def Five (m : ℕ) (A : G → ℂ) : Prop :=
  ∀ z : ℂ, z ^ 5 = 1 → powerCount m z (rowBag A) = if z = 1 then 3 else 1

private theorem tally (hk : 0 < k) (tm : 3 ∣ m) (pm : ¬5 ∣ m)
    (ha : a ∈ roots k) (hb : b ∈ roots k) (ap : (a ^ m) ^ 5 = 1) (bp : (b ^ m) ^ 5 = 1) :
    links m 1 (cycleBag 3 a + cycleBag 5 b) (cycleBag 3 a + cycleBag 5 b) = 20 := by
  have flip : links m 1 (cycleBag 5 b) (cycleBag 3 a) =
      links m 1 (cycleBag 3 a) (cycleBag 5 b) := by
    simpa using links_reverse (one_ne_zero : (1 : ℂ) ≠ 0) m (cycleBag 5 b) (cycleBag 3 a)
  have u := full_block (by decide : Nat.Prime 3) (letter_ne_zero hk.ne' ha)
  rw [links_left, links_right, links_right, flip,
    links_full hk (by decide) ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr pm)
      hb (show (1 : ℂ) ∈ roots 5 from one_pow _),
    links_block u tm, links_block u tm, card_cycleBag, div_one, count_full (by decide) tm,
    ite_eq_left rfl, uniform_block hk (by decide) pm hb bp ap]

private theorem counts (hk : 0 < k) (tm : 3 ∣ m) (pm : ¬5 ∣ m)
    (hb : b ∈ roots k) (bp : (b ^ m) ^ 5 = 1) (zp : z ^ 5 = 1)
    (eq : {1} + rowBag A = cycleBag 3 a + cycleBag 5 b) :
    (if z = 1 then 1 else 0) + powerCount m z (rowBag A) =
      (if a ^ m = z then 3 else 0) + 1 := by
  have one : powerCount m z ({1} : Multiset ℂ) = if z = 1 then 1 else 0 := by
    simp [powerCount, Multiset.count_singleton]
  rw [← one, ← powerCount_add, eq, powerCount_add, count_full (by decide) tm,
    uniform_block hk (by decide) pm hb bp zp]

theorem negative_shape (hk : 0 < k) (n : Fintype.card G = 7) (tm : 3 ∣ m)
    (pm : ¬5 ∣ m) (pow : ∀ x, (A x ^ m) ^ 5 = 1) (h : Double k 3 5 A) :
    (score m A = 13 ∧ Triples m 1 A ∧ Five m A) ∨
      (score m A = 19 ∧ ∃ z, 4 ≤ powerCount m z (rowBag A)) := by
  obtain ⟨_, _, a, ha, b, hb, eq⟩ := (h.minus (by omega)).2
  rw [Assembly.completed, ← Multiset.singleton_add] at eq
  have all (z : ℂ) (hz : z ∈ cycleBag 3 a + cycleBag 5 b) : (z ^ m) ^ 5 = 1 := by
    rw [← eq] at hz
    rcases Multiset.mem_add.mp hz with hz|hz
    · rw [Multiset.mem_singleton.mp hz, one_pow, one_pow]
    obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hz
    exact pow x
  have ap := all a (Multiset.mem_add.mpr (.inl (cycle_origin (by decide) _)))
  have bp := all b (Multiset.mem_add.mpr (.inr (cycle_origin (by decide) _)))
  have tot := tally hk tm pm ha hb ap bp
  rw [← eq, add_unit_links, ← score] at tot
  have one := counts hk tm pm hb bp (one_pow 5) eq
  by_cases e : a ^ m = 1
  · have f : Five m A := by
      intro z zp
      have c := counts hk tm pm hb bp zp eq
      simp only [e, eq_comm (a := (1 : ℂ)) (b := z)] at c
      split_ifs at c ⊢ <;> omega
    have u := f 1 (one_pow 5)
    rw [ite_eq_left rfl] at u
    refine .inl ⟨by omega, ⟨{1}, by simp, ?_, ?_⟩, f⟩
    · intro z hz
      rwa [mem_singleton.mp hz]
    intro z hz
    have nz := mt mem_singleton.mpr hz
    by_cases pos : 0 < powerCount m z (rowBag A)
    · obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp pos)
      obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hw
      exact (f _ (pow x)).trans_le (by simp [nz])
    omega
  rw [ite_eq_right e, ite_eq_left rfl] at one
  have c := counts hk tm pm hb bp ap eq
  rw [ite_eq_right e, ite_eq_left rfl] at c
  exact .inr ⟨by omega, a ^ m, by omega⟩

end ConductorDescent.Interval.Small.Septet
