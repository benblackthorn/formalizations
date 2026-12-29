module

public import Cyc22TinyPacket

public section

noncomputable section
namespace Cyc22Tiny11.Orbit
open scoped BigOperators Classical

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact
variable {K : Type} [Field K] (P : Place K)

theorem times (a : F) (n : ℕ) : (power P.z a)^n = power P.z (a*(n : F)) := by
  induction n with
  | zero => rw [pow_zero,Nat.cast_zero,mul_zero,P.zero]
  | succ n ih => rw [pow_succ,ih,Nat.cast_succ,mul_add,mul_one,P.plus]

theorem product (a t : F) : power (power P.z a) t = power P.z (a*t) := by
  change (power P.z a)^t.val = power P.z (a*t)
  have readback : ∀ j : F, (j.val : F) = j := by decide
  rw [times P,readback]

/-- A common nonzero mode changes both layers by exactly the same unit. -/
@[expose] def mode (P : Place K) (m : F) (hm : m ≠ 0) : Place K where
  z := power P.z (-m)
  two := P.two
  period := by rw [times P,show ((11 : ℕ) : F) = 0 by decide,mul_zero,P.zero]
  live := by
    intro dead
    have nz : (-m : F) ≠ 0 := neg_ne_zero.mpr hm
    have e : (-m) * (-m)⁻¹ = 1 := by rw [mul_comm,inv_mul_cancel₀ nz]
    apply P.origin
    rw [← e,← product P,dead]
    exact one_pow _

/-- Character transform along the last coordinate of an orbit array. -/
@[expose] def frequency (m : F) (Y : Index → K) (b : Bool) (t : F) : K :=
  transform P.z (fun h => Y (b,t,h)) m

theorem translated (m u : F) (v : F → K) :
    (∑ h : F, entry P.z m h * v (h+u)) =
      power P.z ((-m)*u) * transform P.z v m := by
  calc
    _ = power P.z ((-m)*u) * (∑ h : F, entry P.z m (move u h) * v (move u h)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      change power P.z (m*h) * v (h+u) =
        power P.z ((-m)*u) * (power P.z (m*(h+u)) * v (h+u))
      rw [← mul_assoc,← P.plus,show (-m)*u + m*(h+u) = m*h by ring]
    _ = _ := congrArg (fun s => power P.z ((-m)*u) * s)
      (Equiv.sum_comp (move u) (fun h => entry P.z m h * v h))

theorem one_slot (m : F) (hm : m ≠ 0) (Y : Index → K) (b : Bool) (a t : F) :
    (∑ h : F, entry P.z m h * Y (b,t,h+a*t)) =
      entry (mode P m hm).z a t * frequency P m Y b t := by
  have rel := translated P m (a*t) (fun h => Y (b,t,h))
  change _ = power (power P.z (-m)) (a*t) * _
  rw [product P]
  exact rel

end Cyc22Tiny11.Orbit
end
