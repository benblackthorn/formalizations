/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Meter.WordFit
public import HadamardCount.Listing.Program.ListingBasic
public import Mathlib.Data.Nat.Log

/-!
# Bit lengths and the word width

The statement of Theorem 5.1 defines the bit lengths `gramBits G`, b_G =
⌈log₂(2 + ‖G‖_∞)⌉ with `maxEntry G` for ‖G‖_∞, and `boundBits B`, b_B = ⌈log₂(2 + B)⌉ for a
finite entry bound and `0` for an absent one. `wordBits m n b` is the width
`W(m,n,b) = (b+2)n + n + 2b + 2m + 18` of setup and search. `limit_le_pow_width` shows that
`limit E n G` is below `2^(W-1)` at `b = gramBits G` when the clipped entry bound `E` is at
most `maxEntry G`, as `radius_le_maxEntry` shows it is. A finite entry bound enters only
through the setup, so the width does not depend on `boundBits B`.
-/

public section


namespace HadamardCount.Listing.Instructions

/-- Base word bit width before adding the six-bit margin. -/
@[expose] def coreWidth (m n b : ℕ) : ℕ := (b+2)*n + n+2*b+2*m+12
/-- Word bit width `coreWidth m n b + 6` used by setup and search. -/
@[expose] def wordBits (m n b : ℕ) : ℕ := coreWidth m n b+6

theorem maxDiag_le_maxEntry {m : ℕ} (G : ZMat m m) : maxDiag G ≤ maxEntry G := by
  apply Finset.sup_le
  intro i _
  apply le_trans _ (entry_le G i i)
  cases G i i <;> simp

theorem radius_le_maxEntry {m : ℕ} (D : Alphabet) (B : Option ℕ) (G : ZMat m m) :
    clippedBound D B G ≤ maxEntry G := by
  apply (clippedBound_le_clip D B G).trans
  apply le_trans _ (maxDiag_le_maxEntry G)
  cases B <;> simp [clip]

theorem limit_le_pow_width {m n E : ℕ} (G : ZMat m m) (hE : E ≤ maxEntry G) :
    limit E n G < 2 ^ (wordBits m n (gramBits G) - 1) := by
  let b := gramBits G
  let H := coreWidth m n b
  let T := 2^H
  have hT : 1 ≤ T := Nat.one_le_pow _ _ (by decide)
  have leT {a : ℕ} (h : a ≤ H) : 2^a ≤ T := Nat.pow_le_pow_right (by decide) h
  have hG : maxEntry G + 2 ≤ 2^b := by
    simpa [b,gramBits,Nat.add_comm] using (Nat.le_pow_clog (b := 2) (by decide) (2+maxEntry G))
  have hE' : E ≤ 2^b := by omega
  have hr : radix E ≤ 2^(b+2) := by
    simp only [pow_add,pow_two] at *
    unfold radix; omega
  have hq : (radix E)^n ≤ T := by
    apply (Nat.pow_le_pow_left hr n).trans
    rw [← pow_mul]
    apply leT
    dsimp [H,coreWidth]; omega
  have hm' : m ≤ 2^m := (Nat.lt_two_pow_self (n := m)).le
  have hn' : n ≤ 2^n := (Nat.lt_two_pow_self (n := n)).le
  have h2 : n*E^2 ≤ T := by
    calc n*E^2 ≤ 2^n*(2^b)^2 := Nat.mul_le_mul hn' (Nat.pow_le_pow_left hE' _)
         _ = 2^(n+2*b) := by rw [pow_add, ← pow_mul]; congr 2; omega
         _ ≤ T := leT (by dsimp [H,coreWidth]; omega)
  have h3 : E^2 ≤ T := by
    apply (Nat.pow_le_pow_left hE' _).trans
    rw [← pow_mul]; apply leT; dsimp [H,coreWidth]; omega
  have h4 : m*m ≤ T := by
    apply (Nat.mul_le_mul hm' hm').trans
    rw [← pow_add]; apply leT; dsimp [H,coreWidth]; omega
  have h5 : m ≤ T := hm'.trans (leT (by dsimp [H,coreWidth]; omega))
  have h6 : n ≤ T := hn'.trans (leT (by dsimp [H,coreWidth]; omega))
  have hbT : 2^b ≤ T := leT (by dsimp [H,coreWidth]; omega)
  have h7 : maxEntry G ≤ T := by omega
  have h8 : radix E ≤ T := hr.trans (leT (by dsimp [H,coreWidth]; omega))
  have h9 : E ≤ T := hE.trans h7
  have h10 : 16 ≤ T := leT (a := 4) (by dsimp [H,coreWidth]; omega)
  have hAll : limit E n G ≤ 10*T := by unfold limit; omega
  have he : wordBits m n (gramBits G) - 1 = H+5 := by dsimp [wordBits,H,b]
  rw [he,pow_add]
  change limit E n G < T*32
  omega

end HadamardCount.Listing.Instructions
