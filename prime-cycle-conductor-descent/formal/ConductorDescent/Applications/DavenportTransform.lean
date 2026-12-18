module

public import ConductorDescent.Applications.DavenportEnergy
public import Mathlib.Combinatorics.Additive.CauchyDavenport
import ConductorDescent.Applications.DavenportBound
import Mathlib.Tactic.Abel

/-!
# Two descents for critical sumsets

An intermediate translate intersection reduces the smaller summand.
If no such intersection exists, the energy bound expresses the larger
summand itself as a smaller critical sumset.
-/

public section

namespace ConductorDescent.Davenport

open Finset
open scoped Pointwise

variable {p : ℕ} {S T : Finset (ZMod p)}

theorem lower (hp : p.Prime) (hs : 1 ≤ #S) (ht : 1 ≤ #T) (hc : #(S + T) < p) :
    #S + #T - 1 ≤ #(S + T) := by
  have := ZMod.cauchy_davenport hp (card_pos.mp hs) (card_pos.mp ht)
  omega

theorem transform (hp : p.Prime) (hm : #(S + T) = #S + #T - 1)
    (hc : #(S + T) < p) (t : ZMod p) (hs : 2 ≤ #(S ∩ (T + {t})))
    (ht : #(S ∩ (T + {t})) < #S) :
    ∃ A B : Finset (ZMod p), 2 ≤ #A ∧ #A < #S ∧ #T < #B ∧
      #(A + B) = #A + #B - 1 ∧ A + B = S + T := by
  let A := S ∩ (T + {t})
  let B := (S ∪ (T + {t})) + {-t}
  have he : #A + #B = #S + #T := by
    unfold A B
    rw [card_add_singleton, card_inter_add_card_union, card_add_singleton]
  have h : A + B ⊆ S + T := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
    rw [mem_inter, mem_shift] at hx
    rw [mem_shift, sub_neg_eq_add, mem_union, mem_shift, add_sub_cancel_right] at hy
    rcases hy with hy | hy
    · exact mem_add.mpr ⟨_, hy, _, hx.2, by abel⟩
    exact mem_add.mpr ⟨_, hx.1, _, hy, rfl⟩
  change 2 ≤ #A at hs
  change #A < #S at ht
  have hb : #T < #B := by omega
  have hl := lower hp (le_trans (by decide : 1 ≤ 2) hs) (by omega : 1 ≤ #B)
    (lt_of_le_of_lt (card_le_card h) hc)
  have hr : A + B = S + T := eq_of_subset_of_card_le h (by omega)
  exact ⟨A, B, hs, ht, hb, by rw [hr, he, hm], hr⟩

theorem smaller (hp : p.Prime) (hs : 3 ≤ #S) (ht : #S ≤ #T)
    (hm : #(S + T) = #S + #T - 1) (hc : #(S + T) < p)
    (hi : ∀ t : ZMod p, #(S ∩ (T + {t})) ≤ 1 ∨ #(S ∩ (T + {t})) = #S) :
    ∃ U : Finset (ZMod p), 2 ≤ #U ∧ #(S + U) = #S + #U - 1 ∧ S + U = T := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have he := le_card_add_mul_addEnergy S T
  rw [hm, energy_full hi] at he
  obtain ⟨hd, hu⟩ := full_bound hs ht he
  let U := -full S T
  have hd' : #U = #(full S T) := card_neg _
  have h : S + U ⊆ T := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
    obtain ⟨t, hu, rfl⟩ := mem_neg.mp hy
    have he : S ∩ (T + {t}) = S :=
      eq_of_subset_of_card_le inter_subset_left (mem_filter.mp hu).2.ge
    rw [← sub_eq_add_neg, ← mem_shift]
    exact (mem_inter.mp (show x ∈ S ∩ (T + {t}) from he.symm ▸ hx)).2
  have ht' := card_le_card h
  have hl := lower hp (by omega : 1 ≤ #S) (by omega : 1 ≤ #U) (by omega)
  exact ⟨U, by omega, by omega, eq_of_subset_of_card_le h (by omega)⟩

end ConductorDescent.Davenport
