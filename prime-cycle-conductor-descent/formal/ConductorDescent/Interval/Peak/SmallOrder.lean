module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.IntervalCases

/-!
# Groups at the three remaining orders
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

namespace Full

open Subgroup

private theorem unique (n : Nat.card G = 51) [Fact p.Prime] (hp : p = 3 ∨ p = 17) :
    Subsingleton (Sylow p G) := by
  have P : Sylow p G := default
  have dv : Nat.card (Sylow p G) ∣ 51 := n ▸ P.card_dvd_index.trans P.toSubgroup.index_dvd_card
  have test : ∀ i : Fin 52, i.val ∣ 51 → i.val ≡ 1 [MOD p] → i.val = 1 := by
    rcases hp with rfl | rfl <;> decide
  have le := Nat.le_of_dvd (by decide) dv
  exact (Nat.card_eq_one_iff_unique.mp
    (test ⟨_,Nat.lt_succ_of_le le⟩ dv (card_sylow_modEq_one p G))).1

private theorem both (n : Nat.card G = 51) : IsCyclic G := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  let : Subsingleton (Sylow 3 G) := unique n (Or.inl rfl)
  let : Subsingleton (Sylow 17 G) := unique n (Or.inr rfl)
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := G) 3 (by rw [n]; decide)
  obtain ⟨y,hy⟩ := exists_prime_orderOf_dvd_card' (G := G) 17 (by rw [n]; decide)
  have a : IsPGroup 3 (zpowers x) := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers,hx,pow_one])
  have b : IsPGroup 17 (zpowers y) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers,hy,pow_one])
  obtain ⟨P,p1⟩ := a.exists_le_sylow
  obtain ⟨Q,q1⟩ := b.exists_le_sylow
  have dis := IsPGroup.disjoint_of_ne 3 17 (by decide) _ _ P.isPGroup Q.isPGroup
  have c := commute_of_normal_of_disjoint _ _ P.normal_of_subsingleton Q.normal_of_subsingleton
    dis x y (p1 (mem_zpowers x)) (q1 (mem_zpowers y))
  apply isCyclic_of_orderOf_eq_card (x*y)
  rw [c.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx,hy]; decide),hx,hy,n]

theorem cyclic (hp : Nat.Prime p) (lo : 11 ≤ p) (n : Fintype.card G = 4*p-1)
    (hi : Fintype.card G ≤ 72) : IsCyclic G := by
  have bd : p ≤ 18 := by omega
  have poss : p = 11 ∨ p = 13 ∨ p = 17 := by
    interval_cases p <;> revert hp <;> decide
  rw [← Nat.card_eq_fintype_card] at n
  rcases poss with rfl | rfl | rfl
  · let : Fact (Nat.Prime 43) := ⟨by decide⟩
    exact isCyclic_of_prime_card (p := 43) n
  · exact both n
  let : Fact (Nat.Prime 67) := ⟨by decide⟩
  exact isCyclic_of_prime_card (p := 67) n

end Full

end ConductorDescent.Interval.Peak
