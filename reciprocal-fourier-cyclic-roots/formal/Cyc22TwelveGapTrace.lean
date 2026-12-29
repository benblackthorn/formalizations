module

public import Cyc22TwelveGapProducts

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

namespace Gap
open Polynomial

namespace Path
variable {R : Finset K} (g : Path R)

theorem norm3 (hR : R.card = 8) {H : K[X]} (hh : H.natDegree ≤ 5)
    (hs : ∀ x ∈ R, pm (H.eval x)) :
    (H.coeff 5)^2 + (H.eval g.a)^2 + (H.eval g.b)^2 + (H.eval g.c)^2 = 3 := by
  have ht := (g.split (fun x => H.eval x * H.eval x)).trans (sum55 hh hh)
  have h8 : (∑ x ∈ R, H.eval x * H.eval x) = (8:K) := by
    calc
      _ = (∑ _x ∈ R, (1:K)) := by
        apply Finset.sum_congr rfl
        intro x hx
        rcases hs x hx with h | h <;> rw [h] <;> simp
      _ = _ := by rw [Finset.sum_const,hR]; decide
  rw [h8] at ht
  calc
    _ = (8 + (H.eval g.a * H.eval g.a +
        (H.eval g.b * H.eval g.b + H.eval g.c * H.eval g.c))) +
        H.coeff 5 * H.coeff 5 - 8 := by ring
    _ = -8 := by rw [ht]; ring
    _ = _ := by decide

theorem infinity_sq (hR : R.card = 8) {H : K[X]} (hh : H.natDegree ≤ 5)
    (hs : ∀ x ∈ R, pm (H.eval x)) (hn : H ≠ 1) (hm : H ≠ -1) :
    (H.eval g.a + H.eval g.b + H.eval g.c)^2 = 2*(1 - ∏ x ∈ R, H.eval x) := by
  have h := one_norm hR hh hs hn hm
  rw [g.short hh, neg_sq] at h
  simpa only [add_assoc] using h

theorem finite_sq (hR : R.card = 8) {H : K[X]} (hh : H.natDegree ≤ 5)
    (hs : ∀ x ∈ R, pm (H.eval x)) {i : K} (hi : i ∉ R)
    (hn : H ≠ eta i) (hm : H ≠ -eta i) :
    (-H.coeff 5 - ((eta i).eval g.a * H.eval g.a +
      ((eta i).eval g.b * H.eval g.b + (eta i).eval g.c * H.eval g.c)))^2 =
       2*(1 - (∏ x ∈ R, (eta i).eval x) * ∏ x ∈ R, H.eval x) := by
  have hneg : eta i ≠ -H := fun e => hm (by rw [e, neg_neg])
  have h := (g.split (fun x => (eta i).eval x * H.eval x)).trans
    (sum55 (eta_degree i).le hh)
  rw [eta_top, one_mul] at h
  rw [← eq_sub_of_add_eq h]
  exact pair_norm hR (eta_degree i).le hh (eta_signs hi) hs hn.symm hneg

end Path

end Gap

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
