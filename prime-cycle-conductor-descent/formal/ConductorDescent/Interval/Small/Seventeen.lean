module

public import ConductorDescent.Interval.Small.SeventeenEnergy
public import ConductorDescent.Interval.Small.Descent
import ConductorDescent.Interval.Small.SeventeenNegative
import ConductorDescent.SmallNorm.Five
import ConductorDescent.Interval.ShortRows
import ConductorDescent.Interval.StrictRatios

/-!
# At seventeen sites the required agreements leave too few crossing slots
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

private theorem three_labels (ko : Odd k) (least : 5 = k.minFac) (n : Fintype.card G = 17)
    (pair : (A, B) ∈ legendrePairs k G) (l : Double k 5 11 A) (r : Double k 5 11 B) :
    ¬ Cover 55 2 0 (rowBag A) := by
  intro small
  have le (t : G) (ht : t ∈ univ.erase 1) :
      5 * powerCount 11 1 (rowBag (correctedList A B t)) ≤
        powerCount 55 1 (rowBag (correctedList A B t)) + 44 := by
    obtain ⟨L, h, opt⟩ := seventeen_cost ko least n pair l r (mem_erase.mp ht).1
    rcases opt with p | v
    · exact p.2
    exact (v.2.2 (small.corrected (r.cover (by decide) (by decide))
      ko.pos.ne' pair.1 pair.2.1 t)).elim
  have high := sum_le_sum le
  rw [← mul_sum, sum_add_distrib, sum_const, card_erase_of_mem (mem_univ _), card_univ,
    n, smul_eq_mul] at high
  have a : IsRow k A := pair.1
  have b : IsRow k B := pair.2.1
  have := base_total ko.pos a b 11
  have := base_total ko.pos a b 55
  have := (seventeen_energy ko.pos n l).1
  have := (seventeen_energy ko.pos n r).1
  omega

theorem no_seventeen_positive (ko : Odd k) (least : 5 = k.minFac) (n : Fintype.card G = 17)
    (pair : (A, B) ∈ legendrePairs k G) (l : Double k 5 11 A) (r : Double k 5 11 B) : False := by
  have a : IsRow k A := pair.1
  have b : IsRow k B := pair.2.1
  have first := three_labels ko least n pair l r
  have second := three_labels ko least n (swap_pair pair) r l
  obtain ⟨S, T, dis, s, t, left, right, far⟩ := separate_fives ko.pos n l first
  obtain ⟨bad, sum, one, bound⟩ := far_marks ko.pos.ne' a l.left l.right
    (by decide) dis left right far
  have le (u : G) (hu : u ∈ univ.erase 1) :
      5 * powerCount 11 1 (rowBag (correctedList A B u)) + 26 * cuts S T u ≤
        powerCount 55 1 (rowBag (correctedList A B u)) + 148 + 26 * bad u := by
    obtain ⟨L, h, opt⟩ := seventeen_cost ko least n pair l r (mem_erase.mp hu).1
    have := bound B u L h
    rcases opt with ⟨size, low⟩ | ⟨size, low, _⟩ <;> omega
  have high := sum_le_sum le
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_erase_of_mem (mem_univ _),
    card_univ, n, smul_eq_mul, sum, s, t] at high
  have := base_total ko.pos a b 11
  have := base_total ko.pos a b 55
  have := (seventeen_energy ko.pos n l).2 first
  have := (seventeen_energy ko.pos n r).2 second
  omega

theorem seventeen (ko : Odd k) (least : 5 = k.minFac) (n : Fintype.card G = 17) :
    (legendrePairs k G).Nonempty → Assembly.Result k 5 G := by
  have min : 1 < k := lt_of_lt_of_le (by omega : 1 < k.minFac) (Nat.minFac_le ko.pos)
  refine descent ko least (by omega) (nonzero_from_five min least (by decide) (by omega)) ?_
  intro A B pair sa sb
  have l := ((odd_15_17 ko least (.inr n) pair sa).resolve_left (by rintro ⟨e, _⟩; omega)).2
  have r := ((odd_15_17 ko least (.inr n) (swap_pair pair) sb).resolve_left
    (by rintro ⟨e, _⟩; omega)).2
  exfalso
  rcases l with l | l <;> rcases r with r | r
  · exact no_seventeen_positive ko least n pair l r
  · exact no_seventeen_negative ko least n (swap_pair pair) r l
  · exact no_seventeen_negative ko least n pair l r
  exact no_seventeen_negative ko least n pair l r

end ConductorDescent.Interval.Small
