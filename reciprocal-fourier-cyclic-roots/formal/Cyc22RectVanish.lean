module

public import Cyc22RectRows

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

variable {a : Key} {S : Finset Key}

theorem moment_erase (ha : a ∉ S) (u : Key → Key) (i : ℕ) :
    moments S (fun x => u x*(x-a)) i =
      moments (insert a S) u (i+1) - a * moments (insert a S) u i := by
  unfold moments Cyc22.Shared93.Dual.moment
  rw [Finset.sum_insert ha,Finset.sum_insert ha]
  calc
    _ = ∑ x ∈ S, (u x*x^(i+1)-a*(u x*x^i)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [pow_succ]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib,← Finset.mul_sum,pow_succ a]
      ring

/-- Square Vandermonde injectivity, without dividing at a repeated
key in the other layer. Each support here is a set in its own right. -/
theorem moment_vanish (S : Finset Key) (u : Key → Key)
    (law : ∀ i : ℕ, i<S.card → moments S u i=0) : ∀ x ∈ S, u x=0 := by
  induction S using Finset.induction_on generalizing u with
  | empty => simp
  | @insert a S ha ih =>
    have step (i : ℕ) (hi : i<S.card) :
        moments S (fun x => u x*(x-a)) i=0 := by
      have h := Finset.card_insert_of_notMem ha
      rw [moment_erase ha,law (i+1) (by omega),law i (by omega),mul_zero,sub_zero]
    have sub := ih _ step
    have killed (x : Key) (hx : x ∈ S) : u x=0 := by
      have ne : x≠a := fun e => ha (e ▸ hx)
      exact (mul_eq_zero.mp (sub x hx)).resolve_right (sub_ne_zero.mpr ne)
    have origin := law 0 (by rw [Finset.card_insert_of_notMem ha]; omega)
    have rest : (∑ x ∈ S, u x*x^0)=0 :=
      Finset.sum_eq_zero fun x hx => by rw [killed x hx,zero_mul]
    rw [moments,Cyc22.Shared93.Dual.moment,Finset.sum_insert ha,rest,pow_zero,mul_one,
        add_zero] at origin
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|h
    · exact origin
    · exact killed x h

end Cyc22.Rect
