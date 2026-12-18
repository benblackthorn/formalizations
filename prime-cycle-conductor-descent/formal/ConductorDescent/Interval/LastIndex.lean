module

public import ConductorDescent.Interval.LastResidue
import ConductorDescent.Interval.LastCloseness

/-!
# A subgroup of impossible size

The number of large lags omits the identity. Restoring it
gives a subgroup of size between three and seven, which
cannot divide the group order.
-/

public section

namespace ConductorDescent.Interval.Last

universe u v

open Boundary Finset Time Strict
open scoped Classical

variable {G : Type u} [Fintype G] [Group G] {A B : G → ℂ} {h : G → ℕ}

private theorem cardinal (K : Subgroup G) (rule : ∀ t : G, t ∈ K ↔ 34 ≤ h t) :
    Nat.card K = ((off G).filter (fun t => 34 ≤ h t)).card + 1 := by
  have eq : univ.filter (fun t => t ∈ K) =
      insert 1 ((off G).filter (fun t => 34 ≤ h t)) := by
    ext t
    by_cases ne : t = 1
    · simp [ne]
    simp [off, ne, rule]
  have missing : (1 : G) ∉ (off G).filter (fun t => 34 ≤ h t) :=
    fun hit => off_ne (mem_filter.mp hit).1 rfl
  classical
  change Nat.card {t : G // t ∈ K} = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, eq, card_insert_of_notMem missing]

theorem impossible_index (a : IsRow 1001 A) (b : IsRow 1001 B) (n : Fintype.card G = 26)
    (gap : ∀ t ∈ off G, hits A B t 1 = 12 ∨ hits A B t 1 = 34)
    (low : 344 ≤ (∑ t ∈ off G, hits A B t 1))
    (high : (∑ t ∈ off G, hits A B t 1) ≤ 440) : False := by
  obtain ⟨K, rule⟩ := large_subgroup a b n gap
  have size := cardinal (h := fun t => hits A B t 1) K rule
  have div := K.card_subgroup_dvd_card
  rw [Nat.card_eq_fintype_card (α := G), n] at div
  have := high_count (h := fun t => hits A B t 1) n low high gap
  have check : ∀ m : Fin 8, 3 ≤ m.val → ¬m.val ∣ 26 := by decide
  exact check ⟨Nat.card K, by omega⟩ (by change 3 ≤ Nat.card K; omega) div

end ConductorDescent.Interval.Last
