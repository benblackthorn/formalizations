module

public import RFT31A31Bundle
public import Mathlib.Algebra.Algebra.Defs

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

open CyclotomicBank OddBanks

private def twelve (t : ℂ) (a b c d e f g h i j k l : ℚ) : ℂ :=
  scalar31 a*t^1 + (scalar31 b*t^2 + (scalar31 c*t^3 + (scalar31 d*t^4 +
  (scalar31 e*t^5 + (scalar31 f*t^6 + (scalar31 g*t^7 + (scalar31 h*t^8 +
  (scalar31 i*t^9 + (scalar31 j*t^10 + (scalar31 k*t^11 + (scalar31 l*t^12 +
  0)))))))))))

private theorem read_twelve (t : ℂ) (a : Bank) (ha : a 0 = 0) :
    value t a = twelve t (a 1) (a 2) (a 3) (a 4) (a 5) (a 6)
      (a 7) (a 8) (a 9) (a 10) (a 11) (a 12) := by
  simp only [value, Slot, Fin.sum_univ_succ, Fin.sum_univ_zero, Algebra.smul_def]
  change scalar31 (a 0)*t^0 + twelve t (a 1) (a 2) (a 3) (a 4) (a 5) (a 6)
    (a 7) (a 8) (a 9) (a 10) (a 11) (a 12) = _
  rw [ha, map_zero, zero_mul, zero_add]

theorem bank_odd (t : ℂ) (x : Six) : value t (odd x) = dots31 x (rod31 t) := by
  rw [read_twelve t (odd x) rfl]
  change twelve t x.a x.b x.c x.d x.e x.f (-x.f) (-x.e) (-x.d) (-x.c)
    (-x.b) (-x.a) = _
  simp only [twelve, dots31, rod31, map_neg]
  ring

theorem bank_lhs (t : ℂ) (R : ℚ) (x : Six) :
    value t (lhs R x) = scalar31 R * chi31 t - dots31 x (rod31 t) := by
  rw [read_twelve t (lhs R x) rfl]
  change twelve t (R-x.a) (-R-x.b) (R-x.c) (R-x.d) (-R-x.e) (-R-x.f)
    (-R+x.f) (-R+x.e) (R+x.d) (R+x.c) (-R+x.b) (R+x.a) = _
  simp only [twelve, dots31, rod31, chi31, map_neg, map_sub, map_add]
  ring

theorem dots_times (s : ℚ) (x : Six) (F : ℕ → ℂ) :
    dots31 (times s x) F = scalar31 s * dots31 x F := by
  simp only [dots31, times, map_mul]
  ring

end RFT31.OriginalSix.Pilot
