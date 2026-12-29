module

public import Cyc22TwelveGapPath
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

namespace Gap
open Polynomial

theorem one_norm {R : Finset K} (hR : R.card = 8)
    {P : K[X]} (hp : P.natDegree ≤ 5) (sp : ∀ x ∈ R, pm (P.eval x))
    (hd : P ≠ 1) (ha : P ≠ -1) :
    (∑ x ∈ R, P.eval x)^2 = 2 * (1 - ∏ x ∈ R, P.eval x) := by
  have hq : (1 : K[X]).natDegree ≤ 5 := by simp
  simpa using pair_norm hR hp hq sp (fun x _ => by simp [pm]) hd ha

theorem all_pm {R : Finset K} {P : K[X]} (sp : ∀ x ∈ R, pm (P.eval x)) :
    pm (∏ x ∈ R, P.eval x) := by
  induction R using Finset.induction_on with
  | empty => simp [pm]
  | @insert x R hx ih =>
    rw [Finset.prod_insert hx]
    exact pm_product (sp x (Finset.mem_insert_self _ _))
      (ih fun y hy => sp y (Finset.mem_insert.mpr (Or.inr hy)))

theorem eta_signs {R : Finset K} {a : K} (out : a ∉ R) :
    ∀ x ∈ R, pm ((eta a).eval x) := by
  intro x hx
  exact eta_pm (fun e => out (e ▸ hx))

theorem eta_product {R : Finset K} (hR : R.card = 8) {a : K} (out : a ∉ R)
    {u v : K} (hu : pm u) (hv : pm v)
    (hs : (∑ x ∈ R, (eta a).eval x) = -(u + v)) :
    (∏ x ∈ R, (eta a).eval x) = -(u*v) := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hd : eta a ≠ 1 := by
    intro h
    have hh := eta_degree a
    rw [h, natDegree_one] at hh
    omega
  have ha : eta a ≠ -1 := by
    intro h
    have hh := eta_degree a
    rw [h, natDegree_neg, natDegree_one] at hh
    omega
  have hn := one_norm hR (eta_degree a).le (eta_signs out) hd ha
  rw [hs] at hn
  apply mul_left_cancel₀ (by decide : (2:K) ≠ 0)
  calc
    _ = 2 - 2 * (1 - ∏ x ∈ R, (eta a).eval x) := by ring
    _ = 2 - (-(u+v))^2 := by rw [hn]
    _ = _ := by rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide

namespace Path
variable {R : Finset K} (g : Path R)

theorem product_a (hR : R.card = 8) :
    (∏ x ∈ R, (eta g.a).eval x) = -g.bend := by
  have h := g.short (eta_degree g.a).le
  rw [eta_self, zero_add, g.first] at h
  simpa only [one_mul] using eta_product hR g.out_a (Or.inl rfl : pm 1) g.bend_pm h

theorem product_b (hR : R.card = 8) :
    (∏ x ∈ R, (eta g.b).eval x) = 1 := by
  have h := g.short (eta_degree g.b).le
  rw [eta_self, zero_add, eta_skew g.b g.a, g.first, g.second] at h
  simpa using eta_product hR g.out_b (Or.inr rfl : pm (-1)) (Or.inl rfl : pm 1) h

theorem product_c (hR : R.card = 8) :
    (∏ x ∈ R, (eta g.c).eval x) = -g.bend := by
  have h := g.short (eta_degree g.c).le
  rw [eta_self, add_zero, eta_skew g.c g.a, eta_skew g.c g.b, g.second] at h
  have hu : pm (-g.bend) := by
    rcases g.bend_pm with he | he <;> simp [he,pm]
  simpa using eta_product hR g.out_c hu (Or.inr rfl : pm (-1)) h

end Path

end Gap

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
