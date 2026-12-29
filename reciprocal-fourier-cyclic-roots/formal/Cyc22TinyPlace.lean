module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Cyc22PrimeInterpolation

public section

/- Entry convention: the row and column keys multiply in ZMod 11.
   The positive-order-11 generator is supplied in the residue field. -/
noncomputable section
namespace Cyc22Tiny11
open scoped BigOperators Classical

export Legendre.Kary.Signed.C22PrimeNewton (F)
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Power with exponent the natural representative of a residue. -/
@[expose] def power {R : Type} [Monoid R] (z : R) (t : F) : R := z ^ t.val

/-- Nontrivial eleventh root of unity in a field of characteristic two. -/
structure Place (K : Type) [Field K] where
  /-- Chosen nonidentity eleventh root in the characteristic-two field. -/
  z : K
  two : (2 : K) = 0
  period : z ^ 11 = 1
  live : z ≠ 1

namespace Place
variable {K : Type} [Field K]

theorem cancel (P : Place K) (v : K) : v + v = 0 := by
  rw [← two_mul,P.two,zero_mul]

theorem eleven (P : Place K) : (11 : K) = 1 := by
  calc (11 : K) = 1 + 5 * 2 := by ring
       _ = 1 := by rw [P.two,mul_zero,add_zero]

variable (P : Place K)

theorem zero : power P.z 0 = 1 := by
  rw [power,show (0 : F).val = 0 by decide,pow_zero]

theorem origin : power P.z 1 ≠ 1 := by
  rw [power,show (1 : F).val = 1 by decide,pow_one]
  exact P.live

private theorem wrap : ∀ a b : F,
    a.val + b.val = (a+b).val ∨ a.val + b.val = (a+b).val + 11 := by
  decide

theorem plus (a b : F) : power P.z (a+b) = power P.z a * power P.z b := by
  unfold power
  rw [← pow_add]
  rcases wrap a b with h | h
  · rw [h]
  · rw [h,pow_add,P.period,mul_one]

theorem live_power (a : F) : power P.z a ≠ 0 := by
  intro h
  have e := P.plus a (-a)
  rw [add_neg_cancel,P.zero,h,zero_mul] at e
  exact one_ne_zero e

private def move (a : F) : Equiv.Perm F :=
  ⟨fun x => x+a,fun x => x-a,fun x => add_sub_cancel_right x a,fun x => sub_add_cancel x a⟩

theorem orth (a : F) :
    (∑ t : F, power P.z (t*a)) = if a = 0 then 1 else 0 := by
  by_cases h : a = 0
  · simp only [h,mul_zero,ite_true,P.zero,Finset.sum_const,Finset.card_univ,
      ZMod.card,nsmul_eq_mul,mul_one]
    exact P.eleven
  rw [ite_eq_right h]
  by_contra nz
  apply P.origin
  apply mul_left_cancel₀ nz
  rw [mul_one,Finset.sum_mul]
  calc
    _ = ∑ t : F, power P.z (move a⁻¹ t * a) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      change power P.z (t*a) * power P.z 1 = power P.z ((t+a⁻¹)*a)
      rw [add_mul,inv_mul_cancel₀ h,P.plus]
    _ = _ := Equiv.sum_comp (move a⁻¹) (fun t => power P.z (t*a))

theorem pulse (a m : F) :
    (∑ t : F, power P.z (t*a) * power P.z (t*(-m))) = if a = m then 1 else 0 := by
  have combine (t : F) : power P.z (t*a) * power P.z (t*(-m)) = power P.z (t*(a-m)) := by
    rw [← P.plus,show t*a+t*(-m) = t*(a-m) by ring]
  simp only [combine,P.orth,sub_eq_zero]

end Place
end Cyc22Tiny11
end
