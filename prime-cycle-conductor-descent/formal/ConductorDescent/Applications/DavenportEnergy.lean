module

public import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Tactic.Abel

/-!
# Counting full translates by energy

If the intersection of S with a translate of T never has an
intermediate size between one and |S|, the second moment counts
full translates with the common weight |S|² − |S|.
-/

public section

namespace ConductorDescent.Davenport

open Finset
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {S T : Finset G}

theorem mem_shift {x t : G} : x ∈ T + {t} ↔ x - t ∈ T := by
  simp only [mem_add, mem_singleton, exists_eq_left, ← eq_sub_iff_add_eq, exists_eq_right]

private theorem energy_neg (S T : Finset (G)) :
    S.addEnergy (-T) = S.addEnergy T := by
  unfold addEnergy
  refine card_bij' (fun p _ => (p.1, -p.2.2, -p.2.1))
    (fun p _ => (p.1, -p.2.2, -p.2.1)) ?_ ?_ (by simp) (by simp)
  · intro p h
    simp only [mem_filter, mem_product, mem_neg'] at h ⊢
    refine ⟨⟨h.1.1, h.1.2.2, h.1.2.1⟩, ?_⟩
    calc
      _ = p.1.1 + p.2.1 - (p.2.1 + p.2.2) := by abel
      _ = _ := by rw [h.2]; abel
  intro p h
  simp only [mem_filter, mem_product, mem_neg', neg_neg] at h ⊢
  refine ⟨⟨h.1.1, h.1.2.2, h.1.2.1⟩, ?_⟩
  calc
    _ = p.1.1 + p.2.1 - (p.2.1 + p.2.2) := by abel
    _ = _ := by rw [h.2]; abel

private theorem overlap (S T : Finset (G)) (t : G) :
    #{p ∈ S ×ˢ (-T) | p.1 + p.2 = t} = #(S ∩ (T + {t})) := by
  refine card_bij' (fun p _ => p.1) (fun x _ => (x, t - x)) ?_ ?_ ?_ (by simp)
  · intro p h
    obtain ⟨hm, rfl⟩ := mem_filter.mp h
    rw [mem_inter, mem_shift, sub_add_cancel_left]
    exact ⟨(mem_product.mp hm).1, mem_neg'.mp (mem_product.mp hm).2⟩
  · intro x hx
    rw [mem_inter, mem_shift] at hx
    rw [mem_filter, mem_product, mem_neg', neg_sub]
    exact ⟨hx, by simp⟩
  intro p hp
  obtain ⟨_, rfl⟩ := mem_filter.mp hp
  simp

variable [Fintype G]

/-- The shifts for which S fits entirely into the translated T. -/
@[expose]
def full (S T : Finset (G)) : Finset (G) :=
  univ.filter fun t => #(S ∩ (T + {t})) = #S

theorem energy_full (h : ∀ t : G, #(S ∩ (T + {t})) ≤ 1 ∨
    #(S ∩ (T + {t})) = #S) :
    S.addEnergy T = #S * #T + (#S ^ 2 - #S) * #(full S T) := by
  have hsum : ∑ t : G, #(S ∩ (T + {t})) = #S * #T := by
    simp_rw [← overlap]
    rw [sum_card_fiberwise_eq_card_filter]
    simp [card_product]
  have hh (t : G) :
      #(S ∩ (T + {t})) ^ 2 = #(S ∩ (T + {t})) +
        if #(S ∩ (T + {t})) = #S then #S ^ 2 - #S else 0 := by
    split
    · next he =>
        rw [he, Nat.add_sub_of_le (Nat.le_self_pow (by decide : 2 ≠ 0) _)]
    next hn =>
      have := (h t).resolve_right hn
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp this with hs | hs <;> simp [hs]
  rw [← energy_neg, addEnergy_eq_sum_sq]
  simp_rw [overlap, hh]
  rw [sum_add_distrib, hsum, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm _ (_ - _)]
  rfl

end ConductorDescent.Davenport
