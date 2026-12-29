module

public import Cyc22EraseFourPairOrder
public import Cyc22TinyTwoMask
public import Mathlib.Algebra.BigOperators.Ring.Finset

public section

noncomputable section
namespace Cyc22Tiny11.Orbit.PairGate
open scoped BigOperators Classical
open TwoHits

variable {K : Type} [Field K] {p : F → Bool}

theorem recentre (P : Place K) (p : F → Bool) (c u : F) :
    value P.z p u = power P.z (u*c) * value P.z (fun x => p (x+c)) u := by
  unfold value
  rw [← Equiv.sum_comp (move c) (fun a => if p a then power P.z (u*a) else 0),
    Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro a _
  change (if p (a+c) then power P.z (u*(a+c)) else 0) =
    power P.z (u*c) * (if p (a+c) then power P.z (u*a) else 0)
  rw [mul_add,P.plus]
  cases p (a+c) <;> simp [mul_comm]

/-- At the surviving common place, the scalar β³ is a key character.
The centre c satisfies 3c = log_z β³ (the inverse of 3 mod 11 is 4). -/
theorem centre (P : Place K) (h : (value P.z p 1)^33 = 1) :
    ∃ c : F, ∀ x : F, p (4*x+c) = p (x+c) := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have root : IsPrimitiveRoot P.z 11 :=
    IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime P.period P.live)
  have cube : ((value P.z p 1)^3)^11 = 1 := by rw [← pow_mul]; exact h
  obtain ⟨i,hi,e⟩ := root.eq_pow_of_pow_eq_one cube
  let k : F := (⟨i,hi⟩ : Fin 11)
  let c := 4*k
  have phase : power P.z k = (value P.z p 1)^3 := e
  have pos : (4:F)*c = k + 1*c :=
    (by decide : ∀ y : F, 4*(4*y) = y + 1*(4*y)) k
  have fourth : value P.z p 4 = power P.z k * value P.z p 1 := by
    have a := orbit_power P p 1 2
    rw [show (2:F)^2*1 = 4 by decide] at a
    rw [phase,← pow_succ]
    exact a
  let g : F → Bool := fun x => p (x+c)
  have eq : value P.z g 4 = value P.z g 1 := by
    apply mul_left_cancel₀ (P.live_power (4*c))
    change power P.z (4*c) * value P.z (fun x => p (x+c)) 4 =
      power P.z (4*c) * value P.z (fun x => p (x+c)) 1
    rw [← recentre P p c 4,fourth,recentre P p c 1,pos,P.plus,mul_assoc]
  refine ⟨c,fun x => ?_⟩
  have read := same_mask P (by decide : (4:F) ≠ 0) (by decide : (1:F) ≠ 0) eq x
  rw [one_mul] at read
  exact read

end Cyc22Tiny11.Orbit.PairGate
end
