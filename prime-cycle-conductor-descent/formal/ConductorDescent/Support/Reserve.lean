module

public import ConductorDescent.Statements.RangeCounts
import ConductorDescent.Support.Cycles.Lists
import ConductorDescent.Support.Edges
import ConductorDescent.Further.Range.Charge
import ConductorDescent.Interval.PackSize
import ConductorDescent.Interval.EndpointRows
import ConductorDescent.Interval.ListCycles

/-!
# Reserving two places in every lag
-/

public section

namespace ConductorDescent

open Boundary ConductorDescent.Interval Interval.Time Further.Range Finset
open scoped Classical

universe u

variable {k p r : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

omit [Fintype G] in
private theorem costly_le (t : G) (S T : Finset G) (A : G → ℂ) :
    costly A S T t ≤ (chargedSites A S T t).card := by
  apply card_le_card
  intro x hx
  obtain ⟨edge, bad⟩ := mem_filter.mp hx
  obtain ⟨xs, xt⟩ := directed_mem.mp edge
  refine mem_filter.mpr ⟨xs, xt, ?_⟩
  intro q qp he
  rcases (Nat.dvd_prime qp).mp (orderOf_dvd_of_pow_eq_one he) with e | e
  · exact orderOf_eq_one_iff.mp e
  exact (bad (e.symm ▸ qp)).elim

theorem crossing_capacity :
  ∀ (G : Type u) [Group G] [Fintype G] [DecidableEq G] (k p : ℕ),
    LargeRange k p (Fintype.card G) → ∀ A B : G → ℂ, IsRow k A → IsRow k B →
    ∀ L, LagLists k A B L → ∀ a b : ℕ, a.Prime → b.Prime → a ≠ b → a ∣ k → b ∣ k →
    ∀ S T : Finset G, Disjoint S T → CycleBlock A a S → CycleBlock A b T →
      let H := Fintype.card G + 1
      let m := H / p
      (∀ t, t ≠ 1 → costly A S T t + 2 ≤ (L t).length) ∧
      (∑ t ∈ Finset.univ.erase (1 : G), costly A S T t) ≤ (2 * m - 2) * (H - 2) := by
  rintro G _ _ _ k p ⟨_, least, lo, _, _⟩ A B ha _ L split a b pa pb diff _ _ S T _ s t
  have ko := odd_of_least least (by omega)
  have each (r : G) (ne : r ≠ 1) : costly A S T r + 2 ≤ (L r).length := by
    have n := charged_at_lag ko pa pb diff ha s.2 t.2 r (split r ne).packing
    rw [List.length_map] at n
    have := costly_le r S T A
    omega
  refine ⟨each, ?_⟩
  let m := (Fintype.card G + 1) / p
  calc
    _ ≤ ∑ _t ∈ univ.erase (1 : G), (2 * m - 2) := by
        apply sum_le_sum
        intro r hr
        have ne := (mem_erase.mp hr).1
        have n := (split r ne).packing.limit ko least (corrected_length A B r)
        rw [List.length_map] at n
        have := each r ne
        dsimp only [m]
        omega
    _ = _ := by
        rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _), card_univ, mul_comm]
        rfl

theorem crossing_capacity_statement : CrossingCapacity.{u} := crossing_capacity

end ConductorDescent
