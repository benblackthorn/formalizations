module

public import Cyc22TwelveGapPower
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

namespace Gap
open Polynomial

theorem signed_eight (R : Finset K) (hR : R.card = 8) (f : K → K)
    (hp : ∀ x ∈ R, pm (f x))
    (h1 : (R.filter fun x => f x = 1).card ≤ 5)
    (hn : (R.filter fun x => ¬ f x = 1).card ≤ 5) :
    (∑ x ∈ R, f x)^2 = 2 * (1 - ∏ x ∈ R, f x) := by
  let A := R.filter fun x => f x = 1
  let B := R.filter fun x => ¬ f x = 1
  have ha : ∀ x ∈ A, f x = 1 := fun _ hx => (Finset.mem_filter.mp hx).2
  have hb : ∀ x ∈ B, f x = -1 := by
    intro x hx
    obtain ⟨h,fne⟩ := Finset.mem_filter.mp hx
    exact Or.resolve_left (hp x h) fne
  have he : A.card + B.card = 8 :=
    (Finset.card_filter_add_card_filter_not (s := R) (fun x => f x = 1)).trans hR
  have hs : (∑ x ∈ R, f x) = A.card • (1:K) + B.card • (-1:K) := by
    calc
      _ = (∑ x ∈ A, f x) + ∑ x ∈ B, f x :=
        (Finset.sum_filter_add_sum_filter_not R (fun x => f x = 1) f).symm
      _ = (∑ _x ∈ A, (1:K)) + ∑ _x ∈ B, (-1:K) := by
        exact congrArg₂ (· + ·) (Finset.sum_congr rfl ha) (Finset.sum_congr rfl hb)
      _ = _ := by rw [Finset.sum_const, Finset.sum_const]
  have hm : (∏ x ∈ R, f x) = (-1:K)^B.card := by
    calc
      _ = (∏ x ∈ A, f x) * ∏ x ∈ B, f x :=
        (Finset.prod_filter_mul_prod_filter_not R (fun x => f x = 1) f).symm
      _ = (∏ _x ∈ A, (1:K)) * ∏ _x ∈ B, (-1:K) := by
        exact congrArg₂ (· * ·) (Finset.prod_congr rfl ha) (Finset.prod_congr rfl hb)
      _ = _ := by simp [Finset.prod_const]
  rw [hs,hm]
  change A.card ≤ 5 at h1
  change B.card ≤ 5 at hn
  have limits : (A.card = 3 ∧ B.card = 5) ∨
      (A.card = 4 ∧ B.card = 4) ∨ (A.card = 5 ∧ B.card = 3) := by omega
  rcases limits with ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ <;> rw [h,k] <;> decide

theorem pm_product {x y : K} (hx : pm x) (hy : pm y) : pm (x*y) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [pm]

theorem agree {x y : K} (hx : pm x) (hy : pm y) :
    x*y = 1 ↔ x = y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

theorem disagree {x y : K} (hx : pm x) (hy : pm y) (hne : x*y ≠ 1) :
    x = -y := by
  have h : x ≠ y := mt (agree hx hy).mpr hne
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    <;> first | rfl | exact (h rfl).elim

theorem root_limit (R : Finset K) {P : K[X]} (hp : P.natDegree ≤ 5) (hn : P ≠ 0)
    (h : ∀ x ∈ R, P.eval x = 0) : R.card ≤ 5 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact le_of_not_gt (fun hc =>
    hn (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P R h (hp.trans_lt hc)))

theorem pair_norm {R : Finset K} (hR : R.card = 8) {P Q : K[X]}
    (hp : P.natDegree ≤ 5) (hq : Q.natDegree ≤ 5)
    (sp : ∀ x ∈ R, pm (P.eval x)) (sq : ∀ x ∈ R, pm (Q.eval x))
    (hd : P ≠ Q) (ha : P ≠ -Q) :
    (∑ x ∈ R, P.eval x * Q.eval x)^2 =
      2 * (1 - (∏ x ∈ R, P.eval x) * ∏ x ∈ R, Q.eval x) := by
  rw [← Finset.prod_mul_distrib]
  apply signed_eight R hR _ (fun x hx => pm_product (sp x hx) (sq x hx))
  · apply root_limit _ ((natDegree_sub_le P Q).trans (max_le hp hq)) (sub_ne_zero.mpr hd)
    intro x hx
    obtain ⟨hi,he⟩ := Finset.mem_filter.mp hx
    rw [eval_sub, sub_eq_zero]
    exact (agree (sp x hi) (sq x hi)).mp he
  · apply root_limit _ ((natDegree_add_le P Q).trans (max_le hp hq))
      (fun h => ha (eq_neg_iff_add_eq_zero.mpr h))
    intro x hx
    obtain ⟨hi,he⟩ := Finset.mem_filter.mp hx
    rw [eval_add, ← eq_neg_iff_add_eq_zero]
    exact disagree (sp x hi) (sq x hi) he

end Gap

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
