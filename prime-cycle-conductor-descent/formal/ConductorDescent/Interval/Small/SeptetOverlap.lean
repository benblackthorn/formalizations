module

public import ConductorDescent.Interval.Small.SeptetChanges
public import ConductorDescent.SmallNorm.PowerMultiplicity
import ConductorDescent.Interval.AssemblyBags

/-!
# A lag with a repeated cube
-/

public section

namespace ConductorDescent.Interval.Small.Septet

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}


theorem paired_cubes (n : Fintype.card G = 7) (h : Double k 3 3 A) :
    19 ≤ agreements 3 (rowBag A) := by
  obtain ⟨a, _, b, _, eq⟩ := h.plus (by omega)
  rw [eq]
  have one := agreements_lower 3 {1}
  rw [Multiset.card_singleton] at one
  refine le_trans ?_ ((Nat.add_le_add one
    (agreements_add 3 (cycleBag 3 a) (cycleBag 3 b))).trans (agreements_add ..))
  rw [agreements_cycle (by decide), agreements_cycle (by decide)]

theorem Row.repeated (n : Fintype.card G = 7) (h : Row k A) :
    9 ≤ agreements 3 (rowBag A) := by
  rcases h with u | u
  · exact le_trans (by decide) (paired_cubes n u)
  obtain ⟨_, _, a, _, b, _, eq⟩ := (u.minus (by omega)).2
  rw [Assembly.completed] at eq
  have step : powerCount 3 (a ^ 3) (1 ::ₘ rowBag A) ≤ 1 + powerCount 3 (a ^ 3) (rowBag A) := by
    simp [powerCount, Multiset.count_cons]
    split <;> omega
  rw [eq, powerCount_add, powerCount_cycle (by decide)] at step
  have two : 2 ≤ powerCount 3 (a ^ 3) (rowBag A) := by omega
  have count := agreements_one_label 3 (a ^ 3) A
  have mul := Nat.mul_le_mul two (Nat.sub_le_sub_right two 1)
  omega

variable [Group G]

theorem fifth_overlap (hk : 0 < k) (n : Fintype.card G = 7) (l : IsRow k A)
    (h : Double k 3 5 A) (t : G) : 1 ≤ powerCount 5 1 (products t A) := by
  obtain ⟨_, _, a, _, b, _, eq⟩ := (h.minus (by omega)).2
  rw [Assembly.completed] at eq
  have step : powerCount 5 (b ^ 5) (1 ::ₘ rowBag A) ≤ 1 + powerCount 5 (b ^ 5) (rowBag A) := by
    simp [powerCount, Multiset.count_cons]
    split <;> omega
  rw [eq, powerCount_add, powerCount_cycle (by decide)] at step
  have := overlap_bound hk.ne' l 5 (b ^ 5) t
  omega

theorem three_hits (hk : 0 < k) (n : Fintype.card G = 7) (l : IsRow k A)
    (r : IsRow k B) (a : Row k A) (b : Row k B) :
    ∃ t : G, t ≠ 1 ∧ 3 ≤ powerCount 3 1 (rowBag (correctedList A B t)) := by
  by_contra! few
  have := agreements_limit hk l r 3 (c := 2) (fun t h => Nat.le_of_lt_succ (few t h))
  have := a.repeated n
  have := b.repeated n
  omega

theorem five_hits (hk : 0 < k) (n : Fintype.card G = 7) (l : IsRow k A)
    (r : IsRow k B) (a : Double k 3 3 A) (b : Double k 3 3 B) :
    ∃ t : G, t ≠ 1 ∧ 5 ≤ powerCount 3 1 (rowBag (correctedList A B t)) := by
  by_contra! few
  have := agreements_limit hk l r 3 (c := 4) (fun t h => Nat.le_of_lt_succ (few t h))
  have := paired_cubes n a
  have := paired_cubes n b
  omega

end ConductorDescent.Interval.Small.Septet
