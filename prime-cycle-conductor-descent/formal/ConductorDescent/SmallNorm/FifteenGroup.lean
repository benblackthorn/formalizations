module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.GroupTheory.Sylow

/-!
# Commutativity at fifteen sites

The number of Sylow subgroups divides fifteen and is one modulo
the relevant prime. Thus both Sylow subgroups are normal. Elements
of orders three and five commute and their product generates.
-/

public section

namespace ConductorDescent.SmallNorm

universe u

variable {G : Type u} [Group G] [Fintype G]

private theorem unique_sylow (size : Fintype.card G = 15) {p : ℕ} [Fact p.Prime]
    (choice : p = 3 ∨ p = 5) : Subsingleton (Sylow p G) := by
  let P : Sylow p G := default
  have dv := P.card_dvd_index.trans (Subgroup.index_dvd_card _)
  rw [show Nat.card G = 15 from Nat.card_eq_fintype_card.trans size] at dv
  have le := Nat.le_of_dvd (by decide : 0 < 15) dv
  have test : ∀ i : Fin 16, i.val ∣ 15 → (i.val % 3 = 1 ∨ i.val % 5 = 1) → i.val ≤ 1 :=
    by decide
  apply Finite.card_le_one_iff_subsingleton.mp
  refine test ⟨_, Nat.lt_succ_of_le le⟩ dv ?_
  have h := card_sylow_modEq_one p G
  change Nat.card (Sylow p G) % p = 1 % p at h
  rcases choice with rfl | rfl
  · exact .inl h
  exact .inr h

theorem cyclic_fifteen (size : Fintype.card G = 15) : IsCyclic G := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Subsingleton (Sylow 3 G) := unique_sylow size (.inl rfl)
  let : Subsingleton (Sylow 5 G) := unique_sylow size (.inr rfl)
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card (G := G) 3 (by rw [size]; decide)
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card (G := G) 5 (by rw [size]; decide)
  have prime (x : G) (p : ℕ) (eq : orderOf x = p) :
      IsPGroup p (Subgroup.zpowers x) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, eq, pow_one])
  obtain ⟨P, hp⟩ := (prime x 3 hx).exists_le_sylow
  obtain ⟨Q, hq⟩ := (prime y 5 hy).exists_le_sylow
  have comm := Subgroup.commute_of_normal_of_disjoint _ _ P.normal_of_subsingleton
    Q.normal_of_subsingleton (IsPGroup.disjoint_of_ne 3 5 (by decide) _ _ P.isPGroup Q.isPGroup)
    x y (hp (Subgroup.mem_zpowers x)) (hq (Subgroup.mem_zpowers y))
  apply isCyclic_of_orderOf_eq_card (x * y)
  rw [comm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx, hy]; decide),
    hx, hy, Nat.card_eq_fintype_card, size]

end ConductorDescent.SmallNorm
