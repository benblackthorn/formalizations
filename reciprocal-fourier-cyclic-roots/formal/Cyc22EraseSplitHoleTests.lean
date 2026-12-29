module

public import Cyc22EraseSplitFifthSlots

import Mathlib.Algebra.Field.ZMod

public section

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/- Four distinct input holes. The differences have not been
   divided by a column or a potentially zero Fourier value. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quintic
open scoped BigOperators Classical
open Dyad
open Trace
open Quartic

/-- Difference of two powers about the center y. -/
@[expose] def delta (k : ℕ) (a c y : F) := (a-y)^k - (c-y)^k
/-- Alternating weighted combination of two power differences. -/
@[expose] def skew (k : ℕ) (a b c y : F) :=
  (b-c)*delta k a c y - (a-c)*delta k b c y
/-- Two by two determinant of centered power differences. -/
@[expose] def block (i j : ℕ) (a b c y z : F) :=
  delta i a c y * delta j b c z - delta i a c z * delta j b c y

/-- Constancy on pairs of points of the selected subset. -/
@[expose] def Flat (Y : Finset F) (f : F → F) : Prop :=
  ∀ y ∈ Y, ∀ z ∈ Y, f y = f z

variable {Y : Finset F} {a b c : F}

theorem skew2 (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    skew 2 a b c 0 ≠ 0 := by
  rw [show skew 2 a b c 0 = (a-b)*(a-c)*(b-c) by unfold skew delta; ring]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ab) (sub_ne_zero.mpr ac))
    (sub_ne_zero.mpr bc)

theorem not_flat (sz : Y.card = 4) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {k : ℕ} (ks : k=3 ∨ k=4 ∨ k=5) (flat : Flat Y (skew k a b c)) : False := by
  have nz := skew2 ab ac bc
  rcases ks with rfl|rfl|rfl
  · have h := cubic sz _ flat 0 0 (-3*skew 2 a b c 0) (skew 3 a b c 0)
      (by intro y; unfold skew delta; ring)
    exact mul_ne_zero (show (-3:F) ≠ 0 by decide) nz h.2.2
  · have h := cubic sz _ flat 0 (6*skew 2 a b c 0) (-4*skew 3 a b c 0)
      (skew 4 a b c 0) (by intro y; unfold skew delta; ring)
    exact mul_ne_zero (show (6:F) ≠ 0 by decide) nz h.2.1
  · have h := cubic sz _ flat (-10*skew 2 a b c 0) (10*skew 3 a b c 0)
      (-5*skew 4 a b c 0) (skew 5 a b c 0) (by intro y; unfold skew delta; ring)
    exact mul_ne_zero (show (-10:F) ≠ 0 by decide) nz h.1

theorem leading_block (sz : Y.card = 4) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {k : ℕ} (ks : k=3 ∨ k=4)
    (zero : ∀ y ∈ Y, ∀ z ∈ Y, block k k a b c y z = 0) : False := by
  have force (z : F) (hz : z ∈ Y) : skew k a b c z = 0 := by
    let g (i : ℕ) := delta i a c 0 * delta k b c z - delta k a c z * delta i b c 0
    have flat : Flat Y (fun y => block k k a b c y z) := by
      intro y hy t ht
      exact (zero y hy z hz).trans (zero t ht z hz).symm
    rcases ks with rfl|rfl
    · have h := cubic sz _ flat 0 (-3*skew 3 a b c z) (-3*g 2) (g 3)
        (by intro y; unfold g block skew delta; ring)
      exact (mul_eq_zero.mp h.2.1).resolve_left (by decide)
    · have h := cubic sz _ flat (4*skew 4 a b c z) (6*g 2) (-4*g 3) (g 4)
        (by intro y; unfold g block skew delta; ring)
      exact (mul_eq_zero.mp h.1).resolve_left (by decide)
  exact not_flat sz ab ac bc (k := k) (by exact ks.elim Or.inl (fun h => Or.inr (Or.inl h)))
    (fun y hy z hz => (force y hy).trans (force z hz).symm)

theorem cross (i : ℕ) (a b c y z : F) :
    block 1 i a b c y z + block i 1 a b c y z =
    skew i a b c y - skew i a b c z := by
  unfold block skew
  have e (s t : F) : delta 1 s c t = s-c := by unfold delta; ring
  simp only [e]
  ring

theorem no_fifth {q : ℂ} {P N : Finset F}
    (hq : IsPrimitiveRoot q 22) (pair : Halves P N)
    (sz : Y.card=4) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (away : ∀ y ∈ Y, a ≠ y ∧ b ≠ y ∧ c ≠ y)
    (X U Z : ℂ) (nx : X ≠ 0) (nu : U ≠ 0) (nz : Z ≠ 0)
    (sum : X + U + Z = 0)
    (row : ∀ y ∈ Y, X*tones q P (a-y)+U*tones q P (b-y)+Z*tones q P (c-y)=0)
    (h1 : mass P 1=0) (h2 : mass P 2=0) (h3 : mass P 3=0) (h4 : mass P 4=0) :
    False := by
  have zero (y : F) (hy : y ∈ Y) : skew 5 a b c y = 0 := by
    obtain ⟨ha,hb,hc⟩ := away y hy
    obtain ⟨e,f⟩ := three_equal hq pair h1 h2 h3 h4 _ _ _
      (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb) (sub_ne_zero.mpr hc)
      X U Z nx nu nz sum (row y hy)
    simp [skew,delta,e,f]
  exact not_flat sz ab ac bc (k := 5) (by decide)
    (fun y hy z hz => (zero y hy).trans (zero z hz).symm)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quintic
end
