module

public import BHP3SpectralAtlas
public import BHP3SpectralPull
public import BHP3SpectralSeeds

public section

/- d^k changes a letter u into 2^k u. To read B₁ on the TARGET,
start with u=3^k at the source, and so use t=χ(2^k) in both cubics. -/
namespace BHP3Rect.Spectrum
open Transport Polynomial

variable {K : Type*} [CommRing K]

theorem motion (χ : Phase K) (b : K) (u : F) (ν : Plane) (n : ℕ) :
    (block χ b (2^n*u) (turn n ν)).charpoly = (block χ b u ν).charpoly := by
  induction n with
  | zero => rw [turn, pow_zero, one_mul]
  | succ n ih =>
    rw [turn, pow_succ', mul_assoc, across multiplier_route (show Twists d 2 from d_rect), ih]

theorem inverse_power (n : ℕ) : (2 : F)^n * 3^n = 1 := by
  rw [← mul_pow, show (2 : F) * 3 = 1 by decide, one_pow]

theorem return_to_one (χ : Phase K) (b : K) (ν : Plane) (n : ℕ) :
    (block χ b 1 (turn n ν)).charpoly = (block χ b (3^n) ν).charpoly := by
  simpa only [inverse_power] using motion χ b (3^n) ν n

private theorem reflected (χ : Phase K) (b : K) (ν : Plane) (i : Bool) :
    (block χ b 1 (reflectIf i ν)).charpoly = (block χ b 1 ν).charpoly := by
  cases i
  · rfl
  · have h : Twists x 1 := fun a c => by rw [x_rect,one_mul]
    simpa [reflectIf] using across reflection h χ b 1 ν

private theorem crossed_copy (χ : Phase K) (b : K) (ν : Plane) (i : Bool) :
    (block χ b 1 (crossIf i ν)).charpoly = (block χ b 1 ν).charpoly := by
  cases i
  · rfl
  · have h : Twists y 1 := fun a c => by rw [y_rect,one_mul]
    simpa [crossIf] using across crossed h χ b 1 ν

/-- Character phase at the residue of a selected power of two. -/
@[expose] def phaseAt (χ : Phase K) (k : Fin 4) : K := χ.val (2^k.val)

variable [IsDomain K] {χ : Phase K} {b : K}

theorem generic_at (hn : χ.val 1 ≠ 1) (hb : 10*b = 1) (k : Fin 4) (i : Bits) :
    (block χ b 1 (genAt k i)).charpoly =
      (X-1) * g (5*b) (phaseAt χ k) := by
  rw [genAt, reflected, crossed_copy, return_to_one]
  exact (representatives hn hb ((mul_comm ((3 : F)^k.val) (2^k.val)).trans (inverse_power k.val))).1

theorem special_at (hn : χ.val 1 ≠ 1) (hb : 10*b = 1) (k : Fin 4) (i : Bool) :
    (block χ b 1 (speAt k i)).charpoly =
      (X-C ((phaseAt χ k)^3)) * s (5*b) (phaseAt χ k) := by
  rw [speAt, reflected, return_to_one]
  exact (representatives hn hb ((mul_comm ((3 : F)^k.val) (2^k.val)).trans (inverse_power k.val))).2

end BHP3Rect.Spectrum
