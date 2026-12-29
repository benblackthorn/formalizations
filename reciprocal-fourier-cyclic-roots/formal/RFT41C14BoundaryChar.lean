module

import RFT41C14SixSplitLift
public import RFT41C14BoundaryMid

public section

/- The positive seventh wave on the SAME q. Explicit inverse tests
   use minus keys. -/
open RF.T41.Fourteen renaming seven_root → wave_primitive

noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
open RF.T41.Fourteen.PhysicalLength.Chirp
open scoped Classical

variable {q : ℂ}

/-- Power of the negated root indexed by a residue modulo seven. -/
@[expose] def ψ (q : ℂ) (u : K) := (-q)^u.val

theorem ψ_nat (hq : IsPrimitiveRoot q 14) (n : ℕ) : ψ q (n:K) = (-q)^n := by
  rw [ψ,ZMod.val_natCast]
  calc
    _ = (-q)^(n%7+7*(n/7)) := by
      rw [pow_add,pow_mul,(wave_primitive hq).pow_eq_one,one_pow,mul_one]
    _ = _ := by rw [Nat.mod_add_div]

theorem ψ_zero (q : ℂ) : ψ q 0 = 1 := by
  rw [ψ,show (0 : K).val = 0 by rfl,pow_zero]

theorem ψ_add (hq : IsPrimitiveRoot q 14) (x y : K) :
    ψ q (x+y) = ψ q x * ψ q y := by
  have e : ((x.val+y.val : ℕ) : K) = x+y := by
    rw [Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  rw [← e,ψ_nat hq,pow_add]
  rfl

theorem ψ_ne (hq : IsPrimitiveRoot q 14) (x : K) : ψ q x ≠ 0 := by
  intro h
  have p := ψ_add hq x (-x)
  rw [add_neg_cancel,ψ_zero,h,zero_mul] at p
  exact one_ne_zero p

theorem ψ_inj (hq : IsPrimitiveRoot q 14) : Function.Injective (ψ q) :=
  fun x y e => value_inj ((wave_primitive hq).pow_inj (ZMod.val_lt x) (ZMod.val_lt y) e)

theorem wave_read (hq : IsPrimitiveRoot q 14) (i j : K) :
    wave q i j = ψ q (i*j) := by
  have e : ((i.val*j.val : ℕ) : K) = i*j := by
    rw [Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  rw [← e,ψ_nat hq]
  rfl

theorem wave_sum (hq : IsPrimitiveRoot q 14) (u : K) :
    (∑ t : K, ψ q (u*t)) = if u = 0 then 7 else 0 := by
  by_cases z : u = 0
  · simp [z,ψ_zero,ZMod.card]
  rw [ite_eq_right z]
  let e : Equiv.Perm K :=
    { toFun := fun t => t+1, invFun := fun t => t-1
      left_inv := fun t => add_sub_cancel_right t 1
      right_inv := fun t => sub_add_cancel t 1 }
  let S := ∑ t : K, ψ q (u*t)
  have h : S * ψ q u = S := by
    unfold S
    rw [Finset.sum_mul]
    apply Fintype.sum_equiv e
    intro t
    change ψ q (u*t) * ψ q u = ψ q (u*(t+1))
    rw [mul_add,mul_one,ψ_add hq]
  have bad : ψ q u ≠ 1 := fun ne => z (ψ_inj hq (ne.trans (ψ_zero q).symm))
  have test : S * (ψ q u - 1) = 0 := by rw [mul_sub,h,mul_one,sub_self]
  exact (mul_eq_zero.mp test).resolve_right (sub_ne_zero.mpr bad)

theorem image_eq (hq : IsPrimitiveRoot q 14) (x : Slice) (t : K) :
    image q x t = ∑ i : K, ψ q (i*t) * x i := by
  unfold image
  exact Finset.sum_congr rfl fun i _ => by rw [wave_read hq,mul_comm t i]

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
