module

public import ConductorDescent.Interval.TimePacking
public import ConductorDescent.Interval.LagCounts
import ConductorDescent.SmallNorm.OutsideLabels

/-!
# Counting labels after a composite power

Forcing a length uses actual multiplicities. Forcing a whole set
of labels uses only the support.
-/

public section

namespace ConductorDescent.Interval.Time

universe u v

open Boundary Finset
open scoped Classical

variable {k q m : ℕ} {X : Multiset ℂ} {L : List ℕ} {a b : ℂ}

theorem Packing.power_le (pack : Packing k X L) (hk : k ≠ 0)
    (free : ∀ q ∈ L, ¬ q ∣ m) (b : ℂ) :
    powerCount m b X ≤ L.length := by
  induction pack with
  | nil => simp [powerCount]
  | @cons q a _ _ qp _ ha _ ih =>
    have low : powerCount m b (cycleBag q a) ≤ 1 := by
      by_cases mem : b ∈ powerImage m (cycleBag q a)
      · exact (SmallNorm.count_projected (Nat.pos_of_ne_zero hk) ha qp
          (qp.coprime_iff_not_dvd.mpr (free q (by simp))) mem).le
      have zero : powerCount m b (cycleBag q a) = 0 :=
        Multiset.count_eq_zero.mpr fun h => mem (Multiset.mem_toFinset.mpr h)
      omega
    have high := ih (fun r h => free r (List.mem_cons_of_mem _ h))
    rw [powerCount_add, List.length_cons]
    omega

theorem Packing.force (pack : Packing k X L) (hk : k ≠ 0)
    (many : L.length < powerCount m b X) : ∃ q ∈ L, q ∣ m := by
  by_contra! none
  exact many.not_ge (pack.power_le hk none b)

variable {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

theorem corrected_power (m : ℕ) (b : ℂ) (A B : G → ℂ) (t : G) :
    powerCount m b (rowBag (correctedList A B t)) =
      (if 1 = b then 2 else 0) +
        powerCount m b (products t A) + powerCount m b (products t B) := by
  rw [powerCount_row, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option,
    products, products, powerCount_row, powerCount_row]
  simp only [correctedList, completedRow, Sum.elim_inl, Sum.elim_inr, Option.elim_none,
    Option.elim_some, one_pow]
  rw [add_add_add_comm, ← add_assoc]
  split <;> rfl

theorem Packing.products_le {t : G} (pack : Packing k (rowBag (correctedList A B t)) L)
    (hk : k ≠ 0) (free : ∀ q ∈ L, ¬ q ∣ m) (b : ℂ) :
    powerCount m b (products t A) ≤ L.length := by
  have hi := pack.power_le hk free b
  rw [corrected_power] at hi
  omega

end ConductorDescent.Interval.Time
