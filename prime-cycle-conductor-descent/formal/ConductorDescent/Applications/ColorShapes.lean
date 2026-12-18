module

public import ConductorDescent.Applications.ParityProducts
public import ConductorDescent.Applications.ParityLags
public import ConductorDescent.Applications.ParityCounts
import ConductorDescent.Applications.CycleOccurrences

/-!
# Parity values on single and double colors

For two occurrences the product of their signs distinguishes a
zero sum from a sum of absolute value two. Within a doubled label
this product will be the same for all five colors.
-/

public section

namespace ConductorDescent

variable {W : CyclicTime 24 → ℂ} {z : ℂ}

theorem parity_product_empty (h : occurrences W z = 0) : parityProduct W z = 1 := by
  unfold occurrences at h
  rw [parityProduct, Finset.card_eq_zero.mp h, Finset.prod_empty]

theorem parity_single (h : occurrences W z = 1) :
    imbalance W z = parityProduct W z ∧ (imbalance W z = 1 ∨ imbalance W z = -1) := by
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
  rw [imbalance, ← Finset.sum_filter, parityProduct, hi, Finset.sum_singleton,
    Finset.prod_singleton]
  unfold timeParity
  split <;> simp

theorem parity_double (h : occurrences W z = 2) :
    (parityProduct W z = 1 ∧ (imbalance W z = 2 ∨ imbalance W z = -2)) ∨
    (parityProduct W z = -1 ∧ imbalance W z = 0) := by
  obtain ⟨i, j, hne, he⟩ := Finset.card_eq_two.mp h
  have hi : i ∉ ({j} : Finset (CyclicTime 24)) := by simpa
  rw [imbalance, ← Finset.sum_filter, parityProduct, he, Finset.sum_insert hi,
    Finset.prod_insert hi, Finset.sum_singleton, Finset.prod_singleton]
  unfold timeParity
  split_ifs <;> norm_num

/-- Conditions on one row in the case of four nonidentity classes. -/
structure ColorShape (W : CyclicTime 24 → ℂ) : Prop where
  split : SplitsIntoCycles 5 5 (completedRow W)
  marked : occurrences (fifthWord W) 1 = 4
  bound : ∀ z, occurrences W z ≤ 2
  paired : ∀ z w, occurrences W z = 2 → z ^ 5 = w ^ 5 →
    parityProduct W z = parityProduct W w

theorem physical_label (hs : SplitsIntoCycles 5 5 (completedRow W)) (z : ℂ) :
    occurrences (fifthWord W) (z ^ 5) + (if z ^ 5 = 1 then 1 else 0) =
      5 * (occurrences W z + if z = 1 then 1 else 0) := by
  have h := label_multiplicity hs z
  simp only [occurrences_sum, Fintype.sum_option, completedRow, Option.elim_none,
    Option.elim_some, one_pow] at h
  rw [add_comm, add_comm (occurrences W z)]
  simp only [occurrences_sum, fifthWord]
  simpa only [eq_comm (a := (1 : ℂ))] using! h

theorem ColorShape.marked_single (hs : ColorShape W) (hz : z ^ 5 = 1)
    (hp : 0 < occurrences W z) : occurrences W z = 1 := by
  have h := physical_label hs.split z
  rw [hz, hs.marked, ite_eq_left rfl] at h
  split at h <;> omega

end ConductorDescent
