module

import RFT41C14SixSplitLift
public import RFT41C14PrimeSeven
public import Cyc22EraseSplitTags
public import RFT41C14BoundarySubmatrix

public section

/- Both original indices are kept: 8t is the even representative of
   key t and 8t+7 is the odd representative in ZMod 14. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
open RF.T41.Fourteen.PhysicalLength.Chirp
open scoped Classical

variable {q : ℂ}

/-- Residues modulo seven in the support test. -/
abbrev K := @RF.T41.Fourteen.I
/-- Set of projected positions of one parity. -/
abbrev Layer := Finset K

/-- Encode the parity as zero or one. -/
@[expose] def code := @Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.digit

/-- Index modulo fourteen of the specified residue and parity. -/
@[expose] def label (a : Bool) (t : K) : Key := ((8*t.val + 7*code a : ℕ) : Key)

/-- Residue modulo seven of a length-fourteen position. -/
@[expose] def digit (i : Key) : K := (i.val : K)

/-- Parity bit of a length-fourteen position. -/
def odd (i : Key) : Bool := decide (i.val % 2 = 1)

private theorem key_ext {n : ℕ} [NeZero n] {x y : ZMod n} (h : x.val = y.val) : x = y :=
  (ZMod.natCast_zmod_val x).symm.trans
    ((congrArg (fun t : ℕ => (t : ZMod n)) h).trans (ZMod.natCast_zmod_val y))

theorem digit_label (a : Bool) (t : K) : digit (label a t) = t := by
  apply key_ext
  rw [digit,ZMod.val_natCast,label,ZMod.val_natCast]
  have ht : t.val < 7 := ZMod.val_lt t
  cases a
  · change (8*t.val+7*0)%14%7 = t.val
    omega
  · change (8*t.val+7*1)%14%7 = t.val
    omega

theorem odd_label (a : Bool) (t : K) : odd (label a t) = a := by
  rw [odd,label,ZMod.val_natCast]
  cases a
  · change decide ((8*t.val+7*0)%14%2 = 1) = false
    have h : (8*t.val+7*0)%14%2 ≠ 1 := by omega
    exact decide_eq_false h
  · change decide ((8*t.val+7*1)%14%2 = 1) = true
    have h : (8*t.val+7*1)%14%2 = 1 := by omega
    exact decide_eq_true h

theorem label_read (i : Key) : label (odd i) (digit i) = i := by
  apply key_ext
  rw [label,ZMod.val_natCast,digit,ZMod.val_natCast]
  have hi : i.val < 14 := ZMod.val_lt i
  by_cases h : i.val % 2 = 1
  · rw [odd,show decide (i.val % 2 = 1) = true by simp [h]]
    change (8*(i.val%7)+7*1)%14=i.val
    omega
  · rw [odd,show decide (i.val % 2 = 1) = false by simp [h]]
    change (8*(i.val%7)+7*0)%14=i.val
    omega

/-- Bijection between two copies of the seven residues and the fourteen labels. -/
def labels : (K ⊕ K) ≃ Key where
  toFun := Sum.elim (label false) (label true)
  invFun i := if odd i then Sum.inr (digit i) else Sum.inl (digit i)
  left_inv t := by
    cases t <;> simp [digit_label,odd_label]
  right_inv i := by
    have h := label_read i
    cases e : odd i <;> simp [e] at h ⊢ <;> exact h

/-- Residues whose lift of the chosen parity belongs to the mask. -/
@[expose] def layer (U : Mask) (a : Bool) : Layer := Finset.univ.filter (fun t => label a t ∈ U)

theorem mem_layer (U : Mask) (a : Bool) (t : K) : t ∈ layer U a ↔ label a t ∈ U := by
  simp [layer]

theorem partition {R : Type*} [AddCommMonoid R] (f : Key → R) :
    (∑ i, f i) = (∑ t, f (label false t)) + ∑ t, f (label true t) := by
  calc
    _ = ∑ i : K ⊕ K, f (labels i) := (Fintype.sum_equiv labels _ _ (fun _ => rfl)).symm
    _ = _ := by rw [Fintype.sum_sum_type]; rfl

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
