module

public import ConductorDescent.Applications.ArcToneBits

/-!
# Reading a tone after rotating the alphabet

Autocorrelation is symmetric. Keep the smaller of the two
opposite digits, so all ten rotations use the same thirteen
computed entries.
-/

public section

namespace ConductorDescent.Pentagon.Parity

open Grid Binary OddCatalog Nineteen.SignedKeys


/-- Tone columns for one rotated digit, shared between opposite arguments. -/
@[expose]
def source (x : Bits) (a : ℕ) (d : Digit 5) :=
  let e := 2^a*d
  small (tune x) (min e.val (-e).val)

theorem tone_neg (F : Row) (d : Digit 5) : tone F (-d) = tone F d := by
  rw [tone, tone, corr_reverse _ _ d, neg_neg,
    show mark (-d) = mark d by simp [mark], add_right_comm]

theorem tone_spin (F : Row) (a : ℕ) (d : Digit 5) :
    tone (spin a F) d = tone F (2^a*d) := by
  have hc : corr (fun j => spin a F 0 j) (fun j => spin a F 0 j) d =
      corr (fun j => F 0 j) (fun j => F 0 j) (2^a*d) := by
    rw [corr, corr, ← Equiv.sum_comp (unit a) (fun j => (F 0 j : ℤ) * F 0 (j-2^a*d))]
    exact Finset.sum_congr rfl fun j _ => by rw [spin, spin, mul_sub]; rfl
  rw [tone, tone, hc, spin, spin, mul_neg, mark_mul]

theorem read_source {i : ℕ} (hi : i < width) (x : Bits) (a : ℕ) (d : Digit 5) :
    value (source x a d) 4 i = residue (tone (spin a (row x i)) d) := by
  rw [source, small_eq, tone_spin]
  rcases le_total (2^a*d).val (-(2^a*d)).val with h | h
  · rw [min_eq_left h, read_tune hi]
  rw [min_eq_right h, read_tune hi, tone_neg]

end ConductorDescent.Pentagon.Parity
