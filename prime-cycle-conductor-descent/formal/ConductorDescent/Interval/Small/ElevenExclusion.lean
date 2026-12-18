module

import ConductorDescent.Interval.Small.ElevenBalance
public import ConductorDescent.Interval.Small.ElevenSparse

/-!
# Excluding a negative sum at eleven sites
-/

public section

namespace ConductorDescent.Interval.Small

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ}

variable {a b c d z : ℂ}

variable [Group G]

theorem no_negative_eleven (ko : Odd k) (least : 5 = k.minFac) (n : Fintype.card G = 11)
    (pair : (A, B) ∈ legendrePairs k G) (left : Double k 5 7 A)
    (right : Double k 5 5 B ∨ Double k 5 7 B) : False := by
  have cov : Cover 35 2 1 (rowBag B) := by
    rcases right with h | h <;> exact h.cover (by decide) (by decide)
  have lag := lag_eleven ko least n pair (left.cover (by decide) (by decide)) cov
  have a : IsRow k A := pair.1
  have b : IsRow k B := pair.2.1
  have low (t) (ne : t ≠ 1) := lag_lower ko.pos n a left t (lag t ne)
  have h := base_total ko.pos a b 7
  have g := base_total ko.pos a b 35
  have x := negative_energy ko.pos n left
  rcases right with r | r
  · obtain ⟨s, ns, bound⟩ := sparse_lag ko.pos n pair.2.1 r
    have y := positive_energy ko.pos n r
    have le (t) (ht : t ∈ univ.erase (1 : G)) := (low t (mem_erase.mp ht).1).1
    have rev := sum_le_sum le
    have eq := (sum_eq_sum_iff_of_le le).mp (rev.antisymm (by
      rw [sum_add_distrib, sum_const, card_erase_of_mem (mem_univ _), card_univ, n,
        smul_eq_mul, ← mul_sum]
      omega)) s (mem_erase.mpr ⟨ns, mem_univ _⟩)
    have := (low s ns).2.1 bound
    omega
  have y := negative_energy ko.pos n r
  have big := sum_le_sum (s := univ.erase (1 : G))
    (fun t ht => (low t (mem_erase.mp ht).1).2.2 pair.2.1 r)
  rw [sum_add_distrib, sum_const, card_erase_of_mem (mem_univ _), card_univ, n,
    smul_eq_mul, ← mul_sum] at big
  omega

end ConductorDescent.Interval.Small
