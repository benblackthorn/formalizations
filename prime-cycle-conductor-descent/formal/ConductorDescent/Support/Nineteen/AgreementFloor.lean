module

public import ConductorDescent.Statements.NineteenAgreements
import ConductorDescent.Support.Nineteen.SignTypes
import ConductorDescent.Support.Nineteen.CompanionTypes
import ConductorDescent.SmallNorm.NineteenFives
import ConductorDescent.Interval.LagCounts

/-!
# From agreements on pairs of sites to corrected products
-/

public section

namespace ConductorDescent.Statements

open Order19

open Boundary ConductorDescent.Interval Finset

private theorem ordered_agreements (A : Row) :
    agreements A = SmallNorm.agreements 7 (rowBag A) := by
  rw [agreements,card_filter,Fintype.sum_prod_type,SmallNorm.agreements,rowBag,
    Multiset.map_map]
  change _ = ∑ x, powerCount 7 (A x ^ 7) (rowBag A)
  apply sum_congr rfl
  intro x _
  rw [powerCount_row]
  apply sum_congr rfl
  intro y _
  simp only [eq_comm]

private theorem diagonals {k : ℕ} (hk : 0 < k) {A : Row} (row : IsRow k A) :
    powerCount 7 1 (products 1 A) = 19 := by
  have h (x : Time) : A x * star (A x) = 1 := by
    rw [star_eq_inv hk.ne' (row x),mul_inv_cancel₀ (letter_ne_zero hk.ne' (row x))]
  simp only [products,powerCount_row,mul_one,h,one_pow,ite_true,sum_const,card_univ,
    size_time,smul_eq_mul]

private theorem corrected_total {k : ℕ} (hk : 0 < k) {A B : Row}
    (hA : IsRow k A) (hB : IsRow k B) :
    totalAgreements A B + 2 = agreements A + agreements B := by
  let f := fun t => powerCount 7 1 (rowBag (correctedList A B t))
  have h : ∑ t, f t = 2 * 19 + agreements A + agreements B := by
    simp only [f,corrected_count,sum_add_distrib,SmallNorm.agreement_total hk hA,
      SmallNorm.agreement_total hk hB,sum_const,card_univ,size_time,smul_eq_mul,
      ordered_agreements,Nat.mul_comm 19 2]
  have d : f 1 = 40 := by
    rw [show f 1 = _ from corrected_count 7 A B 1,diagonals hk hA,diagonals hk hB]
  rw [← sum_erase_add _ f (mem_univ 1),d] at h
  change (∑ t ∈ univ.erase 1, f t) + 2 = _
  omega

/-- The rows give the lower bound before any use of the lag conditions.
Removing both diagonals and inserting the corrections leaves at least 162. -/
theorem agreement_floor_at_nineteen :
  ∀ k : ℕ, Odd k → 5 = k.minFac → ∀ A B : Row,
    IsRow k A → IsRow k B → VanishingRow k A → ∀ S, DifferenceTriple S →
    ∀ a ∈ roots k, ThreePentagons S B a a a →
      2 * 49 + 5 ≤ agreements A ∧ 16 + 5 * 9 ≤ agreements B ∧
      totalAgreements A B + 2 = agreements A + agreements B ∧
      162 ≤ totalAgreements A B := by
  intro k ho least A B hA hB van S hs a ha eq
  rw [ThreePentagons] at eq
  have left : 103 ≤ agreements A := by
    rw [ordered_agreements]
    exact SmallNorm.first_label (vanishing_iff.mp van)
  have same (z) (hz : z ∈ cycleBag 5 a + (cycleBag 5 a + cycleBag 5 a)) :
      z ^ 5 = a ^ 5 := by
    simp only [Multiset.mem_add,or_self] at hz
    exact cycle_power (by decide) hz
  have nz := letter_ne_zero ho.pos.ne' ha
  have right : 61 ≤ agreements B := by
    rw [ordered_agreements]
    exact SmallNorm.repeated_label nz (by simp [card_cycleBag]) same eq
      (by rw [card_compl,Fintype.card_fin,hs.1]) nz nz rfl rfl rfl
  have total := corrected_total ho.pos hA hB
  exact ⟨left,right,total,by omega⟩

theorem agreement_floor_at_nineteen_statement : AgreementFloorAtNineteen :=
  agreement_floor_at_nineteen

end ConductorDescent.Statements
