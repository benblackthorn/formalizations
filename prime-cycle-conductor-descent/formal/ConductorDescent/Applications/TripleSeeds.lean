module

public import ConductorDescent.Applications.TripleColumns

/-!
# Verifying the proposed smallest masks

Sort by size and symmetry, with the actual membership bits as
a final tie breaker. Each mask is centred and its rank cannot
be decreased by a unit dilation.
-/

public section

namespace ConductorDescent.Triples

open OddCatalog

/-- Bits unchanged on multiplication by d. -/
@[expose]
def fixed (d : ℕ) : ℕ :=
  flip (Plane.anyBit (fun j => seedColumn j ^^^ seedColumn ((d * j) % 29)) 29)

/-- Sort first by size, then by symmetry, then by the mask itself. -/
def tag (j : ℕ) : ℕ :=
  if j < 29 then seedColumn j else if j = 29 then fixed 28 else
    walk 30 seedColumn (fun _ => 1) 29 (if j = 30 then 5 else 9)

/-- The ordering depends only on the mask. -/
def number (S : Part) : ℕ :=
  rank (fun j => if j < 29 then decide ((j : ZMod 29) ∈ S)
    else if j = 29 then decide (pull 28 0 S = S)
    else decide (S.card = if j = 30 then 5 else 9)) 32

private theorem valid : (walk 30 seedColumn (fun _ => 1) 29 4 |||
    walk 30 seedColumn (fun _ => 1) 29 5 ||| walk 30 seedColumn (fun _ => 1) 29 9) =
    DigitCheck.mask 12554 ∧ walk 29 seedColumn id 29 0 &&& DigitCheck.mask 12554 =
    DigitCheck.mask 12554 ∧ smaller seedColumn = 0 := by decide +kernel

private theorem increasing :
    gt (fun j => tag j >>> 1) tag 32 = DigitCheck.mask 12553 := by decide +kernel

variable {i j d : ℕ}

theorem seed_width (h : i < 12554) : i < width := by unfold width; omega

theorem seed_reduced (hi : i < 12554) : Reduced (seed i) := by
  have hb := seed_width hi
  constructor
  · have h := DigitCheck.mask_bit hi
    rw [← valid.1, Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true,
      bit_size hb (by decide), bit_size hb (by decide), bit_size hb (by decide)] at h
    exact or_assoc.mp h
  · apply bit_center hb
    have h := DigitCheck.mask_bit hi
    rw [← valid.2.1, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.1
  · apply bit_least hb
    rw [valid.2.2, Nat.zero_testBit]

theorem fixed_bit (hi : i < 12554) (d : ℕ) :
    (fixed d).testBit i = true ↔ pull d 0 (seed i) = seed i := by
  rw [fixed, flip_bit (seed_width hi), Bool.not_eq_true', Bool.eq_false_iff,
    ne_eq, Plane.anyBit_iff]
  constructor
  · intro h
    ext x
    have he : ¬(seedColumn x.val ^^^ seedColumn ((d * x.val) % 29)).testBit i = true :=
      fun he => h ⟨_, x.val_lt, he⟩
    rw [Nat.testBit_xor] at he
    rw [pull_mem, add_zero, seed, mem_read, mem_read,
      ← ZMod.natCast_zmod_val x, ← Nat.cast_mul, ZMod.val_natCast, ZMod.natCast_zmod_val]
    revert he
    generalize (seedColumn x.val).testBit i = a
    generalize (seedColumn ((d * x.val) % 29)).testBit i = b
    decide +revert
  rintro h ⟨k, hk, he⟩
  have hx := Finset.ext_iff.mp h (k : ZMod 29)
  rw [pull_mem, add_zero, seed, mem_read, mem_read, ← Nat.cast_mul, ZMod.val_natCast,
    ZMod.val_natCast_of_lt hk] at hx
  rw [Nat.testBit_xor, Bool.eq_iff_iff.mpr hx] at he
  simp at he

private theorem ranked (hi : i < 12554) :
    rank (fun j => (tag j).testBit i) 32 = number (seed i) := by
  apply rank_congr
  intro j _
  rw [tag]
  split
  · rename_i hj
    rw [Bool.eq_iff_iff, decide_eq_true_iff, seed, mem_read, ZMod.val_natCast_of_lt hj]
  split
  · rw [Bool.eq_iff_iff, decide_eq_true_iff, fixed_bit hi, Nat.cast_ofNat]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, bit_size (seed_width hi) (by split <;> decide)]
  rfl

private theorem step (hi : i + 1 < 12554) : number (seed i) < number (seed (i + 1)) := by
  have h := DigitCheck.mask_bit (by omega : i < 12553)
  rw [← increasing, gt_bit (seed_width (by omega))] at h
  simp only [Nat.testBit_shiftRight, Nat.add_comm 1 i, ranked hi, ranked (i := i) (by omega)] at h
  exact h

theorem seed_inj (hi : i < 12554) (hj : j < 12554) (h : seed i = seed j) : i = j := by
  have strict (a b : ℕ) (hab : a < b) (hb : b < 12554) : number (seed a) < number (seed b) := by
    induction b with
    | zero => omega
    | succ b ih =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hab) with hh | rfl
      · exact (ih hh (by omega)).trans (step hb)
      exact step hb
  rcases lt_trichotomy i j with hl | rfl | hl
  · exact ((strict _ _ hl hj).ne (congrArg number h)).elim
  · rfl
  exact ((strict _ _ hl hi).ne (congrArg number h.symm)).elim

end ConductorDescent.Triples
