module

public import ConductorDescent.Applications.RefinementRecovery

/-!
# Testing support and sign consistency

A trial that meets the support requirement must avoid opposite
signs in either row. These tests operate on all bit positions
of all assignments simultaneously.
-/

public section

namespace ConductorDescent.Refinement

open Motion

open DigitCheck

/-- Wrong support or wrong absolute value. -/
@[expose]
def invalid (B : Batch) (d : ℕ) (x : ℕ → Lanes) : ℕ :=
  Plane.anyBit (fun i =>
    (repeatBits B.width (2 ^ d) (DigitCheck.mask B.width ^^^ excluded B i) ^^^ (x i).nz) |||
    ((x i).nz &&& (x i).two)) 58

/-- Positions where one specified row carries both signs. -/
@[expose]
def differs (x : ℕ → Lanes) (k : ℕ) : ℕ :=
  (Plane.anyBit (fun j => (x (k + j)).nz &&& (x (k + j)).neg) 29) &&&
  (Plane.anyBit (fun j => (x (k + j)).nz &&&
    ((x (k + j)).nz ^^^ (x (k + j)).neg)) 29)

/-- Every assignment with the prescribed support has constant signs in both rows. -/
@[expose]
def checked (B : Batch) (d : ℕ) : Bool :=
  within B d == DigitCheck.mask B.width && unfilled B == 0 &&
    let x := samples B d
    let z := differs x 0 ||| differs x 29
    (z &&& invalid B d x) == z

variable {B : Batch} {p d o q : ℕ} {u v : ResidueWord} {x : ℕ → Lanes}

private theorem unacceptable (a : Lanes) (q : ℕ) (b : Bool)
    (h : a.atBit q ^ 2 = if b then 0 else 1) :
    (((true ^^ b) ^^ a.nz.testBit q) || (a.nz.testBit q && a.two.testBit q)) = false := by
  rw [Lanes.atBit] at h
  revert h
  exact (by decide : ∀ b n t s, value n t s ^ 2 = (if b then 0 else 1) →
    (((true ^^ b) ^^ n) || (n && t)) = false) _ _ _ _

theorem System.valid (h : System (B.row p) (B.code p) u v) (hp : p < B.width)
    (ho : o < 2 ^ d) (hx : ∀ i < 58, coeff B.width p o (x i) = join u v i) :
    ¬(invalid B d x).testBit (o * B.width + p) = true := by
  rw [invalid, Plane.anyBit_iff]
  rintro ⟨i, hi, he⟩
  have hs := h.squares hp hi
  rw [← hx i hi, coeff] at hs
  rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, repeat_bit hp ho,
    Nat.testBit_xor, mask_bit hp] at he
  have hh := unacceptable (x i) (o * B.width + p) (excluded B i |>.testBit p) hs
  exact Bool.false_ne_true (hh.symm.trans he)

private theorem same_high {i j k : ℕ} (hi : i < 29) (hj : j < 29)
    (h : ¬(differs x k).testBit q = true)
    (hn : (x (k + i)).nz.testBit q = true) (hm : (x (k + j)).nz.testBit q = true) :
    (x (k + i)).neg.testBit q = (x (k + j)).neg.testBit q := by
  by_contra he
  apply h
  rw [differs, Nat.testBit_and, Bool.and_eq_true, Plane.anyBit_iff, Plane.anyBit_iff]
  cases ha : (x (k + i)).neg.testBit q <;> cases hb : (x (k + j)).neg.testBit q
  · exact (he (ha.trans hb.symm)).elim
  · exact ⟨⟨j, hj, by simp [hm, hb]⟩, ⟨i, hi, by simp [hn, ha]⟩⟩
  · exact ⟨⟨i, hi, by simp [hn, ha]⟩, ⟨j, hj, by simp [hm, hb]⟩⟩
  exact (he (ha.trans hb.symm)).elim

private theorem read_sign {a : Lanes} (h : a.atBit q ≠ 0) (hh : a.atBit q ^ 2 = 1) :
    a.atBit q = if a.neg.testBit q then -1 else 1 := by
  have hn := (at_nonzero _ _).mpr h
  rw [Lanes.atBit, hn] at hh ⊢
  exact (by decide : ∀ t s, value true t s ^ 2 = 1 →
    value true t s = if s then -1 else 1) _ _ hh

theorem same_sign {k : ℕ} (hd : ¬(differs x k).testBit q = true)
    (hx : ∀ i < 29, (x (k + i)).atBit q = u (time i))
    (hu : ∀ i < 29, u (time i) ^ 2 = 0 ∨ u (time i) ^ 2 = 1) : Constant u := by
  have hg (i) (hi : i < 29) (hn : u (time i) ≠ 0) :
      (x (k + i)).nz.testBit q = true ∧
      u (time i) = if (x (k + i)).neg.testBit q then -1 else 1 := by
    have hs := (hu i hi).resolve_left ((by decide : ∀ z : ZMod 5, z ≠ 0 → z ^ 2 ≠ 0) _ hn)
    rw [← hx i hi] at hn hs ⊢
    exact ⟨(at_nonzero _ _).mpr hn, read_sign hn hs⟩
  have he (i : CyclicTime 29) : time i.toAdd.val = i := by
    rw [time, ZMod.natCast_zmod_val]
    rfl
  intro a b ha hb
  rw [← he a] at ha ⊢
  rw [← he b] at hb ⊢
  obtain ⟨hn, hi⟩ := hg _ a.toAdd.val_lt ha
  obtain ⟨hm, hj⟩ := hg _ b.toAdd.val_lt hb
  rw [hi, hj, same_high a.toAdd.val_lt b.toAdd.val_lt hd hn hm]

end ConductorDescent.Refinement
