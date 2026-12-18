module

public import ConductorDescent.Applications.ShortAngles

/-!
# Moving a phase by its label

At real parameter `t`, multiply each letter by a phase with angle
`t` times the chosen representative for the chosen power of the letter.
-/

public section

namespace ConductorDescent

/-- Give a letter the angular velocity assigned to its label. -/
@[expose]
noncomputable def tilt (L : ℕ) (h : ℂ → ℝ) (t : ℝ) (z : ℂ) : ℂ :=
  z * turn (t * h (z ^ L))

/-- Apply the same system of angular velocities to all letters of a row. -/
@[expose]
noncomputable def tiltRow {G : Type*} (L : ℕ) (h : ℂ → ℝ) (t : ℝ) (W : G → ℂ) : G → ℂ :=
  fun x => tilt L h t (W x)

variable {h : ℂ → ℝ} {S : Finset ℂ} {d : ℕ}

/-- A tilt leaves absolute values unchanged. -/
theorem norm_tilt (L : ℕ) (h : ℂ → ℝ) (t : ℝ) (z : ℂ) : ‖tilt L h t z‖ = ‖z‖ := by
  rw [tilt, norm_mul, norm_turn, mul_one]

/-- Letters carrying the identity label do not move. -/
theorem CompatibleAngles.stationary {L : ℕ} (ha : CompatibleAngles S d h) {z : ℂ} (hz : z ^ L = 1)
    (t : ℝ) : tilt L h t z = z := by
  rw [tilt, hz, ha.fixed, mul_zero, turn_zero, mul_one]

/-- The phase of a directed product changes according to the difference
of the two assigned velocities. -/
theorem tilt_product (L : ℕ) (h : ℂ → ℝ) (t : ℝ) (a b : ℂ) :
    tilt L h t a * star (tilt L h t b) =
      turn (t * (h (a ^ L) - h (b ^ L))) * (a * star b) := by
  rw [tilt, tilt, star_mul', mul_sub, turn_sub, div_eq_mul_inv,
    Complex.inv_eq_conj (norm_turn _), Complex.star_def]
  ring

/-- For one letter at two parameter values, the product equals the square at the midpoint. -/
theorem tilt_midpoint (h : ℂ → ℝ) (t s : ℝ) (z : ℂ) :
    tilt 5 h ((t + s) / 2) z ^ 2 = tilt 5 h t z * tilt 5 h s z := by
  rw [tilt, tilt, tilt, mul_pow, turn_pow,
    show (↑(2 : ℕ) : ℝ) * ((t + s) / 2 * h (z ^ 5)) = t * h (z ^ 5) + s * h (z ^ 5)
      by rw [Nat.cast_ofNat]; ring,
    turn_add, sq, mul_mul_mul_comm]

/-- Relate the tilt at (1 − n)t to the n-th power of the tilt at t. -/
theorem tilt_multiple (h : ℂ → ℝ) (t : ℝ) (z : ℂ) (n : ℕ) :
    tilt 5 h ((1 - n) * t) z * tilt 5 h t z ^ n = tilt 5 h t z * z ^ n := by
  simp only [tilt, mul_pow, turn_pow]
  rw [mul_mul_mul_comm, ← turn_add]
  ring_nf

/-- A directed product of unit letters is their quotient. -/
theorem product_label (L : ℕ) (a b : ℂ) (hb : ‖b‖ = 1) :
    (a * star b) ^ L = a ^ L / b ^ L := by
  rw [← div_pow, div_eq_mul_inv, Complex.inv_eq_conj hb, Complex.star_def]

end ConductorDescent
