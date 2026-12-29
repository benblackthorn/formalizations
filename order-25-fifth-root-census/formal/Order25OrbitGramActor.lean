module

public import Order25OrbitStabilizer
public import Mathlib.Data.Fintype.Prod
import Order25OrbitStabilizerActor
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

/- Original Site × Site exponent table. Use the same fifth character and
   conjugation convention as Order25LabelsGram; no dependency on its chart.
   Only off-diagonal row Gram is used; no census or actor roster. -/
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer

variable {K : Type*} [CommRing K] [CharZero K]

/-- A constant difference would turn a vanishing inner product into
    a sum of 25 ones after multiplication by the inverse phase. -/
theorem gram_separates (A : Table) (χ : Five → K) (c : K →+* K)
    (h0 : χ 0 = 1) (ha : ∀ x y, χ (x+y) = χ x * χ y)
    (hc : ∀ x, c (χ x) = χ (-x))
    (gram : ∀ i k, i ≠ k → (∑ j : Site, χ (A i j) * c (χ (A k j))) = 0) :
    Function.Injective (fun i => cls (A i)) := by
  intro i k same
  apply Classical.byContradiction
  intro ne
  have shift : ∃ t : Five, ∀ j, A i j = A k j + t := Quotient.exact same
  obtain ⟨t, ht⟩ := shift
  have term (j : Site) : χ (A i j) * c (χ (A k j)) * χ (-t) = 1 := by
    rw [hc, ← ha, ← ha, ht j,
      show A k j + t + -A k j + -t = 0 by ring, h0]
  have size : Fintype.card Site = 25 := by simp [Site, Five, ZMod.card]
  have bad : ((25 : ℕ) : K) = ((0 : ℕ) : K) := by
    calc
      _ = ∑ _j : Site, (1 : K) := by
        rw [Finset.sum_const, Finset.card_univ, size, nsmul_eq_mul, mul_one]
      _ = ∑ j : Site, χ (A i j) * c (χ (A k j)) * χ (-t) := by
        exact Finset.sum_congr rfl (fun j _ => (term j).symm)
      _ = _ := by rw [← Finset.sum_mul, gram i k ne, zero_mul, Nat.cast_zero]
  exact (show (25 : ℕ) ≠ 0 by decide) (Nat.cast_injective bad)

/-- The actor criterion on the same ordered rows with no separation input. -/
theorem actor_iff_of_gram (A : Table) (a : Site) (χ : Five → K) (c : K →+* K)
    (h0 : χ 0 = 1) (ha : ∀ x y, χ (x+y) = χ x * χ y)
    (hc : ∀ x, c (χ x) = χ (-x))
    (gram : ∀ i k, i ≠ k → (∑ j : Site, χ (A i j) * c (χ (A k j))) = 0) :
    HasTranslation A ↔
      ∃ m : Move, Reads m A A ∧ m.cols = Equiv.refl Site ∧ m.rows a ≠ a :=
  actor_iff A a (gram_separates A χ c h0 ha hc gram)

end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer
