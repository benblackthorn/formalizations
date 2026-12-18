module

import ConductorDescent.Interval.Small.Cancellation
import ConductorDescent.Interval.Small.LargeOdd
public import ConductorDescent.Interval.Small.Descent
import ConductorDescent.SmallNorm.Five
import ConductorDescent.Interval.ShortRows
import ConductorDescent.SmallNorm.PowerMultiplicity

/-!
# A pentagon is forced at every nonidentity lag at fifteen sites
-/

public section

namespace ConductorDescent.Interval.Small

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ}

variable {a b c d z : ℂ}

private theorem multiple (l : Uniform k 5 X) : 5 ∣ powerCount 5 1 X := by
  induction l with
  | nil => simp [powerCount]
  | cons r a rp _ _ eq _ ih =>
    subst r
    rw [powerCount_add, count_full rp (dvd_refl _)]
    split <;> simp [ih]

variable [Group G]

private theorem fifteen_lag (ko : Odd k) (least : 5 = k.minFac) (n : Fintype.card G = 15)
    (pair : (A, B) ∈ legendrePairs k G) (l : Double k 7 7 A) (r : Double k 7 7 B)
    (t : G) (ne : t ≠ 1) : 5 ≤ powerCount 5 1 (rowBag (correctedList A B t)) := by
  obtain ⟨S, T, eq, u, v⟩ := lag35 ko least (by omega) pair (l.cover (by decide) (by decide))
    (r.cover (by decide) (by decide)) t ne
  obtain ⟨i, si, _⟩ := multipliers u
  obtain ⟨j, sj, f, hf, part⟩ := multipliers v
  have size := corrected_length A B t
  rw [eq, Multiset.card_add] at size
  obtain rfl : j = 1 := by omega
  rw [Fin.sum_univ_one] at part
  have small := powerCount_other ko.pos.ne' (by decide : Nat.Prime 5)
    (by decide : Nat.Prime 7) (by decide) 1 (hf 0)
  have low : 2 ≤ powerCount 5 1 (rowBag (correctedList A B t)) := by rw [corrected_count]; omega
  rw [eq, part, powerCount_add] at low ⊢
  have := multiple u
  omega

theorem fifteen (ko : Odd k) (least : 5 = k.minFac) (n : Fintype.card G = 15) :
    (legendrePairs k G).Nonempty → Assembly.Result k 5 G := by
  have min : 1 < k := lt_of_lt_of_le (by omega : 1 < k.minFac)
    (Nat.minFac_le ko.pos)
  refine descent ko least (by omega) (nonzero_from_five min least (by decide) (by omega)) ?_
  intro A B pair sa sb
  have l := ((odd_15_17 ko least (.inl n) pair sa).resolve_right (by rintro ⟨e, _⟩; omega)).2
  have r := ((odd_15_17 ko least (.inl n) (swap_pair pair) sb).resolve_right
    (by rintro ⟨e, _⟩; omega)).2
  have high {W : G → ℂ} (d : Double k 7 7 W) :
      7 * links 5 1 (rowBag W) (rowBag W) + 1 = links 35 1 (rowBag W) (rowBag W) + 7 := by
    obtain ⟨a, ha, b, hb, eq⟩ := d.plus (by omega)
    exact both_cancel ko.pos (by decide) (by decide : Nat.Coprime 7 5) ha hb eq
  have a : IsRow k A := pair.1
  have b : IsRow k B := pair.2.1
  have := high l
  have := high r
  have := base_total ko.pos a b 5
  have := base_total ko.pos a b 35
  have le := sum_le_sum (s := univ.erase (1 : G)) (fun t ht =>
    fifteen_lag ko least n pair l r t (mem_erase.mp ht).1)
  have lim := sum_le_sum (s := univ.erase (1 : G))
    (fun t _ => powerCount_le 35 1 (rowBag (correctedList A B t)))
  simp only [corrected_length, sum_const, card_erase_of_mem (mem_univ _), card_univ, n,
    smul_eq_mul] at le lim
  exact False.elim (by omega)

end ConductorDescent.Interval.Small
