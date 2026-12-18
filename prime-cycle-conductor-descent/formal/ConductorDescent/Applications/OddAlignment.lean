module

public import ConductorDescent.Applications.OddSorted
import Mathlib.Algebra.Field.ZMod

/-!
# Matching the primary keys

If two masks have opposite autocorrelations after a relative
dilation, each primary key is bounded by the other. They must
therefore occur within four positions of one another.
-/

public section

namespace ConductorDescent.OddCatalog

/-- Opposite overlap counts with the indicated relative multiplier. -/
@[expose]
def Aligned (i j : ℕ) (d : ZMod 29) : Prop :=
  ∀ t, 5 ∣ differenceCount (sites i) (sites i) t +
    differenceCount (sites j) (sites j) (d * t)

variable {i j : ℕ} {d : ZMod 29}

theorem Aligned.opposite (h : Aligned i j d) (hd : d ≠ 0) (e : Bool) :
    keyBit (pull d 0 (sites j)) (!e) = keyBit (sites i) e := by
  funext n
  have he := h (↑(14 - n / 4 : ℕ))
  have hn : residue (pull d 0 (sites j)) (!e) (↑(14 - n / 4 : ℕ)) =
      residue (sites i) e (↑(14 - n / 4 : ℕ)) := by
    unfold residue
    rw [pull_lag hd]
    cases e <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ite_false, ite_true] <;> omega
  rw [keyBit, keyBit, hn]

theorem Aligned.bound (h : Aligned i j d) (hd : d ≠ 0) (hj : j < width) :
    stamp (sites j) (sign j) ≤ stamp (sites i) (sign i) := by
  have hm := stamp_mono (minimum_score hj hd (!(sign i)))
  unfold stamp at hm
  rw [h.opposite hd] at hm
  exact hm

theorem Aligned.close (h : Aligned i j d) (hd : d ≠ 0) (hi : i < width) (hj : j < width) :
    j < i + 4 := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  have hr : Aligned j i d⁻¹ := by
    intro t
    have hx := h (d⁻¹ * t)
    rwa [mul_inv_cancel_left₀ hd, add_comm] at hx
  exact OddCatalog.close (le_antisymm (hr.bound (inv_ne_zero hd) hi) (h.bound hd hj)) hj

/-- Simultaneous matches at the specified offset and relative multiplier. -/
@[expose]
def possible (d k : ℕ) : ℕ :=
  (space >>> k) &&& flip
    (Plane.anyBit (fun t => key 1 0 t ^^^ (key d space t >>> k)) 56)

theorem Aligned.possible_bit {a k : ℕ} (h : Aligned i (i + k) a)
    (hd : (a : ZMod 29) ≠ 0) (hj : i + k < width) :
    (possible a k).testBit i = true := by
  have hi : i < width := by omega
  rw [possible, Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_comm k i, space_bit hj,
    Bool.true_and, flip_bit hi, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Plane.anyBit_iff]
  rintro ⟨t, _, hx⟩
  rw [Nat.testBit_xor, Nat.testBit_shiftRight, Nat.add_comm k i, key_bit hj hd,
    key_bit (d := 1) hi (by decide), space_bit hj, Nat.zero_testBit, Nat.cast_one, pull_id,
    show true = !false from rfl, h.opposite hd] at hx
  simp at hx

end ConductorDescent.OddCatalog
