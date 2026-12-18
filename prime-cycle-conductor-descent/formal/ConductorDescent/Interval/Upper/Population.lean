module

public import ConductorDescent.Interval.Upper.WholeRow
import ConductorDescent.SmallNorm.PowerMultiplicity

/-!
# The multiplicity of a label in a completed triple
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

namespace Triple

theorem census (w : Triple k A) (q : ℕ) (z : ℂ) :
    powerCount q z w.whole =
      ∑ i, powerCount q z (cycleBag (w.width i) (w.phase i)) := by
  rw [whole, powerCount_add, powerCount_add, Fin.sum_univ_three, add_assoc]
  rfl

theorem score (w : Triple k A) (q r : ℕ) (z : ℂ) :
    (w.indices r).card + q * (w.codes q).count z =
      ∑ i, ((if w.width i = r then 1 else 0) +
        (if w.width i = q then (if w.phase i ^ q = z then q else 0) else 0)) := by
  rw [codes, Multiset.count_map, ← filter_val, card_val, indices, indices, card_filter,
    card_filter, sum_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp_all

theorem population_bound (hk : 0 < k) (qp : q.Prime) (choice : ∀ i,
    w.width i = q ∨ w.width i = r) (diff : q ≠ r) (z : ℂ) :
    powerCount q z w.whole ≤ (w.indices r).card + q * (w.codes q).count z := by
  rw [census, score]
  apply sum_le_sum
  intro i _
  obtain ⟨pr, _, hz, _⟩ := w.facts i
  rcases choice i with a | a
  · rw [ite_eq_left a, ite_eq_right (a.trans_ne diff), zero_add, a, count_full qp (dvd_refl _)]
  rw [ite_eq_left a]
  exact (powerCount_other hk.ne' qp pr (a.trans_ne diff.symm) _ hz).trans (Nat.le_add_right _ _)

theorem population (hk : 0 < k) (qp : q.Prime) (choice : ∀ i,
    w.width i = q ∨ w.width i = r) (diff : q ≠ r) (size : q * r = 143)
    (base : ∀ i, w.tag i = 1) (root : z ^ r = 1) :
    powerCount q z w.whole = (w.indices r).card + q * (w.codes q).count z := by
  rw [census, score]
  apply sum_congr rfl
  intro i _
  obtain ⟨pr, _, hz, _⟩ := w.facts i
  rcases choice i with a | a
  · rw [ite_eq_left a, ite_eq_right (a.trans_ne diff), zero_add, a, count_full qp (dvd_refl _)]
  have cop := (Nat.coprime_primes pr qp).mpr (a.trans_ne diff.symm)
  rw [ite_eq_left a, ite_eq_right (a.trans_ne diff.symm), add_zero, count_coprime hk hz pr cop, a,
    ← pow_mul, size, root]
  exact ite_eq_left (base i).symm

end Triple

end ConductorDescent.Interval.Upper
