module

public import Cyc22Shared93Phase

public section

open RF.T41.Fourteen.Newton.JZero renaming spin → sign

namespace Cyc22.Rect.Grading.Regular.Singleton

open Cyc22.Shared93

/- Actual literal wave and signed physical entry surfaces, independent
of lower-width roster cardinality and old square-carrier reconstruction. -/
/-- Character value at the twelfth power of the given root. -/
@[expose] noncomputable def tone := @Cyc22.Shared93.W

/-- Sign factor negative precisely when both parity bits are set. -/
@[expose] noncomputable def factorBit (l b : Bool) : ℂ := if l && b then -1 else 1

theorem signed_entry {q : ℂ} (hq : IsPrimitiveRoot q 22)
    (l b : Bool) (x t : Key) :
    q^((label l x).val*(label b t).val)=factorBit l b*tone q (x*t) := by
  change Cyc22.LengthInterface.coeff q (label l x) (label b t)=_
  rw [entry_label hq l b x t]
  change phase l b*W q (x*t)=factorBit l b*W q (x*t)
  cases l <;> cases b <;> simp [phase,sign,factorBit]

/-- Fourier entry at the product of the natural representatives of two positions. -/
@[expose] noncomputable def addr (q : ℂ) (i j : Site) := q^(i.val*j.val)

end Cyc22.Rect.Grading.Regular.Singleton
