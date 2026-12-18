module

public import ConductorDescent.Further.Range.IntegralGap
import ConductorDescent.Interval.Realization
import ConductorDescent.Interval.Splitting

/-!
# Collapsing the cycles beside a singleton

A sum of fewer than p letters cannot vanish unless it is empty.
Taking qth powers in a row of positive sign therefore leaves
one plus q times a nonzero integral sum.
-/

public section

namespace ConductorDescent.Further.Range

open Boundary ConductorDescent.Interval

universe u

variable {k p q r h : ℕ} {G : Type u} {A B : G → ℂ} {X Y : Multiset ℂ}

open Finset

variable {d j : ℕ} {S T F : Finset ℂ}

private theorem short_sum (hk : 0 < k) (least : p = k.minFac) (pos : 0 < j)
    (small : j < p) (a : Fin j → ℂ) (row : IsRow k a) : (∑ i, a i) ≠ 0 := by
  intro van
  have sz : (rowBag a).card = j := by rw [card_rowBag, Fintype.card_fin]
  have zero : (rowBag a).sum = 0 := van
  have small' : (rowBag a).card < p ^ 2 := by
    rw [sz, sq]
    exact small.trans_le (Nat.le_mul_self _)
  have cyc := cycles_below_threshold hk (letters_rowBag a row) (threshold least small') zero
  generalize rowBag a = X at sz cyc
  cases cyc with
  | nil => simp at sz; omega
  | cons r c rp rd _ _ =>
    rw [Multiset.card_add, card_cycleBag] at sz
    have := Nat.minFac_le_of_dvd rp.two_le rd
    omega

variable [Fintype G]

theorem collapse (hk : 0 < k) (least : p = k.minFac) (pq : p ≤ q) (qp : q.Prime)
    (size : 1 < Fintype.card G) (short : Fintype.card G < p ^ 2) (plus : Plus k q B) :
    ∃ w : ℂ, w ∈ AddSubgroup.closure (roots k) ∧ w ≠ 0 ∧
      rowSum (fun x => B x ^ q) = 1 + q * w := by
  obtain ⟨_, X, eq, cyc⟩ := plus
  obtain ⟨j, len, c, hc, part⟩ := multipliers cyc
  have card := congrArg Multiset.card eq
  rw [card_rowBag, Multiset.card_add, Multiset.card_singleton, len] at card
  have pos : 0 < j := by
    by_contra! h
    rw [show j = 0 by omega, zero_mul] at card
    omega
  have small : j < p := by
    by_contra! h
    have := Nat.mul_le_mul h pq
    rw [sq] at short
    omega
  have row : IsRow k (fun i => c i ^ q) := fun i => letter_pow (hc i)
  refine ⟨∑ i, c i ^ q, AddSubgroup.sum_mem _ (fun i _ => AddSubgroup.subset_closure (row i)),
    short_sum hk least pos small _ row, ?_⟩
  have poweq : rowSum (fun x => B x ^ q) = ((rowBag B).map (· ^ q)).sum := by
    rw [rowBag, Multiset.map_map]
    rfl
  rw [poweq, eq, Multiset.map_add, Multiset.sum_add, Multiset.map_singleton,
    Multiset.sum_singleton, one_pow, part, ← cycle_product, rowBag, Multiset.map_map]
  change 1 + (∑ x : Fin j × Fin q, (c x.1 * root q ^ x.2.val) ^ q) = _
  simp only [Fintype.sum_prod_type, fun a i => cycle_entry_power q a i qp.pos, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum]

variable [Group G]

theorem no_collapse (hk : 0 < k) (least : p = k.minFac) (lo : 11 ≤ p)
    (pq : p ≤ q) (qp : q.Prime) (cop : q.Coprime r)
    (size : 1 < Fintype.card G) (short : Fintype.card G < p ^ 2)
    (ha : IsRow k A) (hb : IsRow k B) (plus : Plus k q B)
    (lags : ∀ t : G, t ≠ 1 → Uniform k r (rowBag (correctedList A B t))) : False := by
  obtain ⟨w, hw, nz, eq⟩ := collapse hk least pq qp size short plus
  have mem {U : G → ℂ} (row : IsRow k U) :
      rowSum (fun x => U x ^ q) ∈ AddSubgroup.closure (roots k) :=
    AddSubgroup.sum_mem _ (fun i _ => AddSubgroup.subset_closure (letter_pow (row i)))
  exact integral_gap hk (by omega : 3 ≤ q) (mem ha) (mem hb) hw nz eq
    (powered_identity hk ha hb cop lags)


end ConductorDescent.Further.Range
