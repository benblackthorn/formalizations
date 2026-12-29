module

public import Cyc22EraseSplitGap

import Mathlib.Algebra.Field.ZMod

public section

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/- A finite interpolation kernel for the exclusive four keys.
   Both polynomial degree and nonzero leading term follow from
   the three actual moments, not a list of normalized masks. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quartic
open scoped BigOperators Classical
open Dyad
open Trace

/-- Monic cubic with zero quadratic coefficient. -/
@[expose] def H (A B x : F) := x^3+A*x+B

/-- Homogeneous sum of all monomials of total degree ten in the two inputs. -/
@[expose] def wedge (j x : F) :=
  j^0*x^10 + j^1*x^9 + j^2*x^8 + j^3*x^7 + j^4*x^6 + j^5*x^5 +
  j^6*x^4 + j^7*x^3 + j^8*x^2 + j^9*x^1 + j^10*x^0

theorem wedge_value (j x : F) : wedge j x = 1 - if j=x then 1 else 0 := by
  by_cases eqn : j=x
  · subst j
    calc
      _ = (11:F)*x^10 := by unfold wedge; ring
      _ = _ := by rw [show (11:F)=0 by decide,zero_mul,ite_eq_left rfl,sub_self]
  rw [ite_eq_right eqn,sub_zero]
  apply mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm eqn))
  calc
    _ = x^11 - j^11 := by unfold wedge; ring
    _ = _ := by rw [fermat,fermat,one_mul]

/-- Power moment of the cubic values on the selected transformed positions. -/
@[expose] def coeff (P : Finset F) (a : F → F) (A B : F) (k : ℕ) :=
  ∑ j ∈ P, H A B (a j)*(a j)^k

theorem fourth_node {P : Finset F} {a : F → F} {A B : F}
    (card : P.card = 4) (inj : Function.Injective a)
    (nz : ∀ j ∈ P, H A B (a j) ≠ 0)
    (z0 : coeff P a A B 0 = 0) (z1 : coeff P a A B 1 = 0)
    (z2 : coeff P a A B 2 = 0) : coeff P a A B 3 ≠ 0 := by
  intro z3
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < P.card by linarith only [card])
  apply nz j hj
  refine vandermonde P inj (fun i => H A B (a i)) ?_ j hj
  intro k hk
  have cases_k : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by
    exact (show ∀ i : Fin 4, i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 by decide)
      ⟨k,by rwa [card] at hk⟩
  rcases cases_k with rfl | rfl | rfl | rfl
  · exact z0
  · exact z1
  · exact z2
  · exact z3

/-- Weighted sum of degree-ten interpolation kernels with cubic coefficients. -/
@[expose] def interp (P : Finset F) (a : F → F) (A B x : F) :=
  ∑ j ∈ P, H A B (a j) * wedge (a j) x

theorem at_key {P : Finset F} {a : F → F} {A B : F}
    (inj : Function.Injective a) (z0 : coeff P a A B 0 = 0) (x : F) :
    interp P a A B x = 0 ∨ interp P a A B x = -H A B x := by
  have tot : (∑ j ∈ P, H A B (a j)) = 0 := by simpa [coeff] using z0
  have e : interp P a A B x = -(∑ j ∈ P, H A B (a j) * (if a j=x then 1 else 0)) := by
    unfold interp
    simp only [wedge_value,mul_sub,mul_one,Finset.sum_sub_distrib,tot,zero_sub]
  by_cases hit : ∃ j ∈ P, a j = x
  · right
    obtain ⟨j,hj,eqn⟩ := hit
    rw [e,Finset.sum_eq_single j]
    · simp [eqn]
    · intro i _ ne
      have out : a i ≠ x := fun f => ne (inj (f.trans eqn.symm))
      rw [ite_eq_right out,mul_zero]
    · exact fun miss => (miss hj).elim
  · left
    rw [e]
    have z : (∑ j ∈ P, H A B (a j) * (if a j=x then 1 else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [ite_eq_right (fun f => hit ⟨j,hj,f⟩),mul_zero]
    rw [z,neg_zero]

theorem expansion {P : Finset F} {a : F → F} {A B : F}
    (z0 : coeff P a A B 0 = 0) (z1 : coeff P a A B 1 = 0)
    (z2 : coeff P a A B 2 = 0) (x : F) :
    let c := coeff P a A B
    interp P a A B x =
      c 3*x^7 + c 4*x^6 + c 5*x^5 + c 6*x^4 + c 7*x^3 + c 8*x^2 + c 9*x + c 10 := by
  have e (j : F) : H A B (a j) * wedge (a j) x =
    (H A B (a j) * (a j)^0) * x^10 +
    (H A B (a j) * (a j)^1) * x^9 +
    (H A B (a j) * (a j)^2) * x^8 +
    (H A B (a j) * (a j)^3) * x^7 +
    (H A B (a j) * (a j)^4) * x^6 +
    (H A B (a j) * (a j)^5) * x^5 +
    (H A B (a j) * (a j)^6) * x^4 +
    (H A B (a j) * (a j)^7) * x^3 +
    (H A B (a j) * (a j)^8) * x^2 +
    (H A B (a j) * (a j)^9) * x^1 +
    (H A B (a j) * (a j)^10) * x^0 := by
    unfold wedge
    ring
  dsimp only
  unfold interp
  simp only [e,Finset.sum_add_distrib,← Finset.sum_mul]
  unfold coeff at z0 z1 z2 ⊢
  rw [z0,z1,z2]
  ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quartic
end
