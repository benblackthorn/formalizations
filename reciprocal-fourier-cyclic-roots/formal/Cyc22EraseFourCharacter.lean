module

public import Cyc22EraseFourTemplates

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Chi
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame

/-- Quadratic character on the eleven-element field with value zero at zero. -/
@[expose] def chi (x : ZMod 11) : ℤ :=
  if x = 0 then 0 else if x = 1 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 9 then 1 else -1

/-- Integer character value of the difference of two layer coordinates. -/
@[expose] def entry (h i : K) : ℤ := chi (fld i - fld h)

/-- The minus case transposes the *argument* before reading the character. -/
@[expose] def side (plus : Bool) (h i : K) : ℤ := if plus then entry h i else entry i h

/-- Signed quadratic character of the affine slope. -/
@[expose] def factor (plus : Bool) (w : MapKey) : ℤ :=
  if plus then chi (step w) else -chi (step w)

theorem mul_char (x y : ZMod 11) : chi (x * y) = chi x * chi y := by
  have h : ∀ i j : K, chi (fld i * fld j) = chi (fld i) * chi (fld j) := by decide
  exact h x y

theorem skew : ∀ h i : K, entry i h = -entry h i := by decide

theorem unit (plus : Bool) (w : MapKey) : factor plus w * factor plus w = 1 := by
  have h : ∀ v : Fin 10, chi (fld v.succ) * chi (fld v.succ) = 1 := by decide
  cases plus <;> simpa [factor, step] using h w.2

theorem entry_move (w : MapKey) (h i : K) :
    entry (aff w h) (aff w i) = chi (step w) * entry h i := by
  change chi ((fld w.1 + step w * fld i) - (fld w.1 + step w * fld h)) =
    chi (step w) * chi (fld i - fld h)
  rw [add_sub_add_left_eq_sub, ← mul_sub, mul_char]

theorem side_move (plus : Bool) (w : MapKey) (h i : K) :
    side plus (aff w h) (aff w i) = factor plus w * entry h i := by
  cases plus
  · change entry (aff w i) (aff w h) = -chi (step w) * entry h i
    rw [entry_move, skew h i, mul_neg, neg_mul]
  · exact entry_move w h i

/-- Weights e_a−e_b+2(e_c−e_d); t,r certify a two-square minor at anchor c. -/
structure Pick where
  /-- First position of the unweighted difference in the character test. -/
  a : K
  /-- Second position of the unweighted difference in the character test. -/
  b : K
  /-- Position subtracted from the central value in the doubled difference. -/
  d : K
  /-- Second row of the centered character minor. -/
  t : K
  /-- Second noncentral column of the character minor. -/
  r : K

/-- Five selected positions for each of fourteen column templates. -/
@[expose] def pick (j : Fin 14) : Pick :=
  match j.val with
  | 0 => ⟨1, 5, 0, 6, 2⟩
  | 1 => ⟨1, 5, 0, 7, 3⟩
  | 2 => ⟨1, 5, 0, 6, 4⟩
  | 3 => ⟨1, 5, 0, 6, 8⟩
  | 4 => ⟨1, 5, 0, 6, 9⟩
  | 5 => ⟨7, 10, 0, 6, 1⟩
  | 6 => ⟨7, 10, 0, 6, 2⟩
  | 7 => ⟨7, 10, 0, 6, 3⟩
  | 8 => ⟨7, 10, 0, 8, 4⟩
  | 9 => ⟨7, 10, 0, 6, 5⟩
  | 10 => ⟨1, 8, 5, 2, 8⟩
  | 11 => ⟨8, 3, 7, 6, 3⟩
  | 12 => ⟨6, 9, 2, 5, 9⟩
  | _ => ⟨5, 10, 9, 1, 10⟩

/-- Affine image of the five selected positions. -/
@[expose] def shift (w : MapKey) (s : Pick) : Pick :=
  ⟨aff w s.a, aff w s.b, aff w s.d, aff w s.t, aff w s.r⟩

/-- Difference of the first pair plus twice the difference from the central value. -/
@[expose] def rail (c : K) (s : Pick) (f : K → ℤ) : ℤ :=
  f s.a - f s.b + 2 * (f c - f s.d)

/-- Two by two minor after subtracting the central column. -/
@[expose] def minor (c : K) (s : Pick) (B : K → K → ℤ) : ℤ :=
  (B c s.a - B c c) * (B s.t s.r - B s.t c) -
  (B c s.r - B c c) * (B s.t s.a - B s.t c)

/-- Membership and distinctness conditions for the character minor. -/
@[expose] def Supported (p : LayerPair) (c : K) (s : Pick) : Prop :=
  c ∈ p.1 ∧ s.t ∈ p.1 ∧ c ∈ p.2 ∧ s.a ∈ p.2 ∧ s.b ∈ p.2 ∧
  s.d ∈ p.2 ∧ s.r ∈ p.2 ∧ s.a ≠ s.b ∧ s.a ≠ c ∧ s.a ≠ s.d

theorem support : ∀ j : Fin 14, Supported (template j) 0 (pick j) := by
  unfold Supported
  decide

theorem vanishes : ∀ (j : Fin 14) (h : K), h ∈ (template j).1 →
    rail 0 (pick j) (entry h) = 0 := by decide

theorem minor_nonzero : ∀ j : Fin 14, minor 0 (pick j) entry ≠ 0 := by decide

theorem zero_mass (c : K) (s : Pick) : rail c s (fun _ => 1) = 0 := by
  simp [rail]

theorem one_coordinate {p : LayerPair} {c : K} {s : Pick} (hs : Supported p c s) :
    rail c s (fun i => if s.a = i then 1 else 0) = 1 := by
  obtain ⟨_, _, _, _, _, _, _, ab, ac, ad⟩ := hs
  simp [rail, ab, ac, ad]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Chi
end
