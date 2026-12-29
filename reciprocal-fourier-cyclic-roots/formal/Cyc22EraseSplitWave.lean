module

import Cyc22Shared93Phase
public import Cyc22EraseSplitTags
public import Cyc22EraseOrthogonal

public section

/- Positive physical coefficients. The short transform is at
   q^12, not at an independently selected primitive root. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split
open scoped BigOperators Classical

variable {q : ℂ}

open Cyc22.Shared93 renaming half → minus

theorem tag_power (hq : IsPrimitiveRoot q 22) (b : Bool) (t : Key) :
    q^(tag b t).val = q^(raw b t) := by
  change q^(raw b t % 22) = q^(raw b t)
  have e := congrArg (fun n : ℕ => q^n) (Nat.mod_add_div (raw b t) 22)
  simpa only [pow_add,pow_mul,hq.pow_eq_one,one_pow,mul_one] using e

theorem tag_phase (hq : IsPrimitiveRoot q 22) (b d : Bool) (j i : Key) :
    phase q (tag b j) (tag d i) =
      (-1 : ℂ)^(digit b * digit d) * ((q^12)^j.val)^i.val := by
  have decomp : raw b j * raw d i =
      22 * (5 * digit b * digit d + 6 * digit b * i.val +
        6 * j.val * digit d + 6 * j.val * i.val) +
      (11 * (digit b * digit d) + 12 * (j.val * i.val)) := by
    unfold raw
    ring
  rw [phase,coeff,pow_mul,tag_power hq,← pow_mul,Nat.mul_comm (raw b j),
    pow_mul,tag_power hq,← pow_mul,Nat.mul_comm (raw d i),decomp]
  simp only [pow_add,pow_mul,hq.pow_eq_one,one_pow,one_mul,minus hq]

/-- Value of a grid function in the selected parity layer. -/
@[expose] def component (x : G → ℂ) (b : Bool) (i : Key) := x (tag b i)

/-- Length-eleven Fourier transform with the twelfth power of the given root. -/
@[expose] def shortWave (q : ℂ) (x : Key → ℂ) (j : Key) :=
  ∑ i : Key, ((q^12)^j.val)^i.val * x i

theorem physical_split (hq : IsPrimitiveRoot q 22) (x : G → ℂ) (b : Bool) (j : Key) :
    fwd q x (tag b j) =
       shortWave q (component x false) j +
         (if b then -1 else 1) * shortWave q (component x true) j := by
  rw [fwd,two_sums]
  cases b <;> simp [tag_phase hq,digit,shortWave,component,Finset.sum_neg_distrib]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split
end
