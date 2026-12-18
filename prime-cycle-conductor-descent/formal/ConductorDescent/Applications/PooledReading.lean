module

public import ConductorDescent.Applications.PooledFits

/-!
# The bit for the actual pair

The index supplied by the packing lemma reads the correct support
and singleton information at all signed positions.
-/

public section

namespace ConductorDescent.Pooled

/-- A simultaneous reading of the two words. -/
structure Reading (u v : Word) (x : List ℕ) (t : ℕ) : Prop extends Listing u v x where
  valid : (all x).testBit t = true
  read : ∀ r < 2, ∀ i ∈ signed x,
    Read (lookup x.length (addr x r i)) t (number (row u v r) i)

variable {u v : Word} {x : List ℕ} {t r i : ℕ}

theorem bit_omit {a b : ℕ} :
    (omitBits a b).testBit t = true ↔ a.testBit t = true ∧ b.testBit t ≠ true := by
  rw [omitBits, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit t <;> cases b.testBit t <;> decide

theorem reading (h : Repeated u v) (hx : Listing u v x) : ∃ t, Reading u v x t := by
  obtain ⟨c, ⟨t, ht⟩, hc⟩ := packing (h.fits hx)
  refine ⟨t, hx, ?_, fun r hr i hi => ?_⟩
  · rw [all, lookup_eq, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (ht 0).lt
  rw [lookup_eq]
  have he := ht (addr x r i)
  rw [hc r hr i hi] at he
  exact he

theorem Reading.present_bit (h : Reading u v x t) (hr : r < 2) (hi : i ∈ signed x) :
    (present x r i).testBit t = true ↔ i ∈ digits (row u v r) :=
  (h.read r hr i hi).present.trans number_pos

theorem Reading.once_bit (h : Reading u v x t) (hr : r < 2) (hi : i ∈ signed x) :
    (once x r i).testBit t = true ↔ number (row u v r) i = 1 :=
  (h.read r hr i hi).once

theorem Reading.active_bit (h : Reading u v x t) {j : ℕ}
    (hr : r < 2) (hi : i ∈ signed x) (hj : j ∈ signed x) :
    (active x (r, i, j)).testBit t = true ↔
      i ∈ digits (row u v r) ∧ j ∈ digits (row u v r) := by
  simp only [active, Nat.testBit_and, Bool.and_eq_true,
    h.present_bit hr hi, h.present_bit hr hj]

theorem Reading.active (h : Reading u v x t) {j : ℕ}
    (hr : r < 2) (hi : i ∈ digits (row u v r)) (hj : j ∈ digits (row u v r)) :
    (Pooled.active x (r, i, j)).testBit t = true :=
  (h.active_bit hr (h.covers hi) (h.covers hj)).mpr ⟨hi, hj⟩

end ConductorDescent.Pooled
