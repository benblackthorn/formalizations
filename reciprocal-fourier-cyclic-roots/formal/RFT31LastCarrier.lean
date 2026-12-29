module

public import RFT31LastIndices
public import RFT31GraphFourier

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

open CongruenceTorus

/-- CRT projections, written on the actual roots; no choice of a log. -/
theorem combine_four {x u v w : ℂ} (hx : IsPrimitiveRoot x 13)
    (hu : IsPrimitiveRoot u 3) (hv : IsPrimitiveRoot v 4) (hw : IsPrimitiveRoot w 5) :
    ∃ ξ : ℂ, IsPrimitiveRoot ξ conductor ∧ ξ^300 = x ∧ ξ^520 = u ∧
        ξ^585 = v ∧ ξ^156 = w := by
  let ξ := x*u*v*w
  have part {z : ℂ} {m a : ℕ} (h : IsPrimitiveRoot z m) (ha : a%m = 1) : z^a = z := by
    rw [← periodic h.pow_eq_one, ha, pow_one]
  have kill {z : ℂ} {m a : ℕ} (h : IsPrimitiveRoot z m) (ha : m ∣ a) : z^a = 1 :=
    (h.pow_eq_one_iff_dvd _).mpr ha
  have h1 : ξ^300 = x := by
    unfold ξ
    rw [mul_pow, mul_pow, mul_pow, part (a := 300) hx (by decide),
      kill (a := 300) hu (by decide),
      kill (a := 300) hv (by decide),
      kill (a := 300) hw (by decide), mul_one, mul_one, mul_one]
  have h2 : ξ^520 = u := by
    unfold ξ
    rw [mul_pow, mul_pow, mul_pow, kill (a := 520) hx (by decide),
      part (a := 520) hu (by decide),
      kill (a := 520) hv (by decide),
      kill (a := 520) hw (by decide), one_mul, mul_one, mul_one]
  have h3 : ξ^585 = v := by
    unfold ξ
    rw [mul_pow, mul_pow, mul_pow, kill (a := 585) hx (by decide),
      kill (a := 585) hu (by decide),
      part (a := 585) hv (by decide),
      kill (a := 585) hw (by decide), one_mul, one_mul, mul_one]
  have h4 : ξ^156 = w := by
    unfold ξ
    rw [mul_pow, mul_pow, mul_pow, kill (a := 156) hx (by decide),
      kill (a := 156) hu (by decide),
      kill (a := 156) hv (by decide),
      part (a := 156) hw (by decide), one_mul, one_mul, one_mul]
  refine ⟨ξ, ⟨?_, ?_⟩, h1,h2,h3,h4⟩
  · unfold ξ
    rw [mul_pow, mul_pow, mul_pow, kill (a := 780) hx (by decide),
      kill (a := 780) hu (by decide),
      kill (a := 780) hv (by decide),
      kill (a := 780) hw (by decide), one_mul, one_mul, one_mul]
  · intro n hn
    have pos {z : ℂ} {m a : ℕ} (h : IsPrimitiveRoot z m) (ha : ξ^a = z) : m ∣ n := by
      apply h.dvd_of_pow_eq_one n
      rw [← ha, pow_flip, hn, one_pow]
    exact (show Nat.Coprime 156 5 by decide).mul_dvd_of_dvd_of_dvd
      ((show Nat.Coprime 39 4 by decide).mul_dvd_of_dvd_of_dvd
        ((show Nat.Coprime 13 3 by decide).mul_dvd_of_dvd_of_dvd
          (pos hx h1) (pos hu h2)) (pos hv h3)) (pos hw h4)

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry
