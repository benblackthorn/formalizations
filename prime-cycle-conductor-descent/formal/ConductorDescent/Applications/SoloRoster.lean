module

public import ConductorDescent.Applications.SoloCheck

/-!
# A roster test for a full row opposite a binary row

Use the odd sites when there are ten or fifteen of them.
When there are twenty or twenty-five, use the even sites.
The count check justifies prescribing five negative signs.
-/

public section

namespace ConductorDescent.Solo

open Motion Refinement DigitCheck

/-- Either physical mask at an address. -/
@[expose]
def sites (n : ℕ) (r : Bool) := if r then rightMask n else leftMask n

/-- Read a selected parity of a mask. -/
@[expose]
def column (n : ℕ) (r b : Bool) (i : ℕ) : Bool :=
  (if r then yBit n (i % 29) else xBit n (i % 29)) == b

/-- Choose the smaller class, with fifteen treated as small. -/
@[expose]
def useOdd (n : ℕ) (r : Bool) : Bool := decide (count (column n r true) 29 ≤ 15)

/-- Check a bound of seven free signs when the size test alone does not suffice. -/
@[expose]
def accept (n : ℕ) (r : Bool) : Bool :=
  let M := column n r (useOdd n r)
  let k := count M 29
  decide (k ≤ 10 ∨ k = 15) && (decide (k ≤ 5) || check M k 7)

/-- Each row is tested against a binary opposite row. -/
@[expose]
def Certified (n : ℕ) : Prop :=
  ∀ r U V, FourCodes U → FourCodes V → oddSites U = sites n r → Counts 4 U V →
    Unsplit 4 V → ¬Full U

/-- A consecutive interval of addresses. -/
@[expose]
def Span (a l : ℕ) : Prop := ∀ i, a ≤ i → i < a + l → Certified i

variable {U V : Heights} {n a l k : ℕ} {r : Bool}

theorem position_eq (h : oddSites U = sites n r) (b : Bool) :
    positions U b = column n r b := by
  funext i
  have hx : low (U (time i)) = decide ((i : ZMod 29) ∈ oddSites U) := by
    rw [Bool.eq_iff_iff, low, decide_eq_true_iff, decide_eq_true_iff, odd_mem, Int.odd_iff]
    rfl
  cases r <;>
    simp [positions, chosen, column, hx, h, sites, leftMask, rightMask, ZMod.val_natCast]

private theorem full_impossible (ha : accept n r = true) (hu : FourCodes U)
    (hv : FourCodes V) (hm : oddSites U = sites n r) (hc : Counts 4 U V)
    (hs : Unsplit 4 V) : ¬Full U := by
  intro hf
  simp only [accept, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ha
  rw [← position_eq hm] at ha
  obtain ⟨hl, e, he⟩ := five hu hf hc _ ha.1
  exact no_input rfl (ha.2.resolve_left hl.not_ge) (input hu (separate hv hs hc) he)

theorem certified (ha : accept n false = true) (hb : accept n true = true) :
    Span n 1 := by
  intro i hi hi' r U V hu hv he hc hs
  obtain rfl : i = n := by omega
  cases r
  · exact full_impossible ha hu hv he hc hs
  exact full_impossible hb hu hv he hc hs

/-- Read both rows at all the addresses of one group. -/
@[expose]
def tested (a l : ℕ) : Bool :=
  (List.range l).all fun j => accept (a + j) false && accept (a + j) true

theorem span (h : tested a l = true) : Span a l := by
  intro i hi hl
  have hh := List.all_eq_true.mp h (i - a) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_cancel' hi, Bool.and_eq_true] at hh
  exact certified hh.1 hh.2 i le_rfl (Nat.lt_succ_self _)

theorem Span.append (h : Span a l) (g : Span (a + l) k) :
    Span a (l + k) := by
  intro i hi hi'
  rcases lt_or_ge i (a + l) with he | he
  · exact h i hi he
  exact g i he (by omega)

end ConductorDescent.Solo
