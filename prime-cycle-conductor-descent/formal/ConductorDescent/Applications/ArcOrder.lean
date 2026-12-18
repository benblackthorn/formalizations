module

public import ConductorDescent.Applications.ArcSites

/-!
# Ordering the four parity copies

Apply translation and reflection by permuting the three-bit
fields. Strict inequalities against both mirrored copies specify
which rows have distinct reflected images.
-/

public section

namespace ConductorDescent.Pentagon.Parity

open Grid Binary OddCatalog Nineteen.SignedKeys


/-- Reordered fields after the two flag operations. -/
@[expose]
def turned (x : Bits) (u t : Bool) :=
  fields 3 fun a =>
    let j : ZMod 2 := (a/25 : ℕ) + (t.toNat : ZMod 2)
    let d : Digit 5 := (a%25 : ℕ)
    if u then site x (-j).val (-d).val else site x j.val d.val

/-- The three order conditions for leading rows. -/
@[expose]
def early (x : Bits) :=
  gt (turned x false true) x 150 &&& flip (gt x (turned x true false) 150) &&&
    flip (gt x (turned x true true) 150)

/-- Both reflected images are strictly larger. -/
@[expose]
def doubled (x : Bits) :=
  gt (turned x true false) x 150 &&& gt (turned x true true) x 150

theorem at_turn (x : Bits) (i : ℕ) (u t : Bool) :
    value (turned x u t) 150 i = number (Parity.shift u t (row x i)) := by
  rw [turned, show 150 = 50*3 from rfl, read_fields (by decide), number]
  apply pack_congr
  intro a _
  cases u <;> simp only [Bool.false_eq_true, ite_false, ite_true, site_val] <;> rfl

variable {x : Bits} {i : ℕ}

theorem early_bit (hi : i < width) (h : (early x).testBit i = true) :
    number (row x i) < number (roll 1 (row x i)) ∧
    number (row x i) ≤ number (mirror (row x i)) ∧
    number (row x i) ≤ number (roll 1 (mirror (row x i))) := by
  simp only [early, Nat.testBit_and, Bool.and_eq_true, polarity hi, le_bit hi,
    at_turn, Parity.shift, Bool.toNat_false, Bool.toNat_true, ite_true, Bool.false_eq_true,
    ite_false, roll_zero] at h
  have he : number (row x i) = value x 150 i := read_number (read_lt _ _ _)
  rw [he]
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem doubled_bit (hi : i < width) (x : Bits) :
    (doubled x).testBit i = wide (row x i) := by
  have he : number (row x i) = value x 150 i := read_number (read_lt _ _ _)
  apply Bool.eq_iff_iff.mpr
  simp only [doubled, Nat.testBit_and, Bool.and_eq_true, polarity hi, wide,
    decide_eq_true_eq, at_turn, Parity.shift, Bool.toNat_false, Bool.toNat_true, ite_true,
    roll_zero, he]

end ConductorDescent.Pentagon.Parity
