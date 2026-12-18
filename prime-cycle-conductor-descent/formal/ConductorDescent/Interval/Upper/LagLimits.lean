module

public import ConductorDescent.Interval.Upper.LagTotals

/-!
# Capacity at order thirty-six, summed over all thirty-five lags
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

open Finset
open scoped Classical

variable {z : ℂ}
  {w : Triple k A} {v : Triple k B}

open SmallNorm

variable {m : ℕ} {D S T : Finset ℂ}

variable [Group G]

theorem upper_13 (b : Bounds k 11 G) (pair : (A, B) ∈ legendrePairs k G)
    (n : Fintype.card G = 36) (first : w.TwoPrimes) (last : v.TwoPrimes)
    (neg : w.e = 1) (a : IsRow 143 A) (c : IsRow 143 B) (h : Counts k 4 A B)
    (s : Spare 11 (fixed (w.axis 13) (v.axis 13)) S) :
    (∑ z ∈ S, (links 13 z (rowBag A) (rowBag A) + links 13 z (rowBag B) (rowBag B))) ≤
      35 * (S.card * 2 + 13 * (1 - v.e)) := by
  obtain ⟨i, j⟩ := Triple.at_36 first n
  obtain ⟨p, q⟩ := Triple.at_36 last n
  have l := w.mixed_size
  have r := v.mixed_size
  rw [i, j, neg] at l
  rw [p, q] at r
  have left := w.axis_size 11
  have right := v.axis_size 11
  have cost : 2 + (w.mixedDirections.card + v.mixedDirections.card) +
      (fixed (w.axis 11) (v.axis 11)).card ≤ 13 := by
    have f := fixed_card (left.trans (by omega : (w.indices 11).card ≤ 1))
      (right.trans (by omega : (v.indices 11).card ≤ 2))
    change (fixed (w.axis 11) (v.axis 11)).card ≤ 3 at f
    rcases v.mark with e | e <;> rw [e] at r <;> omega
  have each (t : G) (ht : t ∈ univ.erase 1) :
      Strict.mass 13 S (rowBag (correctedList A B t)) ≤ S.card * 2 + 13 * (1 - v.e) := by
    obtain ⟨X, Y, eq, cx, cy, lx, _⟩ := h t (mem_erase.mp ht).1
    have sub : Y ≤ rowBag (correctedList A B t) := eq.symm ▸ le_add_self
    have all := lag_letters a c t
    have letters : AllLetters 143 Y := fun z hz => all z (Multiset.mem_of_le sub hz)
    obtain ⟨u, value, high⟩ := off_capacity b pair first last w.retained v.retained
      sub cy letters cost
    rw [eq] at all ⊢
    have st : AllLetters 143 X := fun _ hx => all _ (Multiset.mem_add.mpr (.inl hx))
    have m := constant_mass b.odd.pos (by decide : Nat.Coprime 13 11) rfl cx st lx s (by decide)
    rw [Strict.mass_add, m]
    have := spare_mass s 13 Y
    omega
  rw [← nontrivial_lags a c s fixed_one (by decide)]
  have := sum_le_sum each
  rwa [sum_const, card_erase_of_mem (mem_univ _), card_univ, n, smul_eq_mul] at this

theorem lower_11 (hk : 0 < k) (n : Fintype.card G = 36)
    (a : IsRow 143 A) (c : IsRow 143 B) (h : Counts k 4 A B)
    (s : Spare 13 (fixed D T) S) :
    35 * (S.card * 4) ≤
      ∑ z ∈ S, (links 11 z (rowBag A) (rowBag A) + links 11 z (rowBag B) (rowBag B)) := by
  have each (t : G) (ht : t ∈ univ.erase 1) :
      S.card * 4 ≤ Strict.mass 11 S (rowBag (correctedList A B t)) := by
    obtain ⟨X, Y, eq, _, cy, _, length⟩ := h t (mem_erase.mp ht).1
    have all := lag_letters a c t
    rw [eq] at all ⊢
    have st : AllLetters 143 Y := fun _ hx => all _ (Multiset.mem_add.mpr (.inr hx))
    have m := constant_mass hk (by decide : Nat.Coprime 11 13) rfl cy st length s (by decide)
    rw [Strict.mass_add, m]
    exact Nat.le_add_left _ _
  rw [← nontrivial_lags a c s fixed_one (by decide)]
  have := sum_le_sum each
  rwa [sum_const, card_erase_of_mem (mem_univ _), card_univ, n, smul_eq_mul] at this

end ConductorDescent.Interval.Upper
