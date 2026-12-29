module

public import RFT31P17Lift
public import RFT31P17Spectrum

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17

open RigidTrace

theorem fixed_sample {x y ξ u : ℂ} (hx : Carries x y ξ ξ) (hu : Carries x y u u)
    (j : Time) : Carries x y (sample ξ u j) (sample ξ u j) := by
  refine (hx.pow (digit j)).mul ?_
  unfold bit
  split
  · exact hu
  · simpa only [Int.cast_one] using Carries.integer x y 1

theorem fixed_lag {x y ξ u v : ℂ} (hx : Carries x y ξ ξ)
    (hu : Carries x y u u) (hv : Carries x y v v) (h : Time) :
    Carries x y (lag ξ u v h) (lag ξ u v h) := by
  unfold lag
  refine Carries.sum Finset.univ ?_
  exact fun j => (fixed_sample hx hu (j + h)).mul (fixed_sample (hx.pow 2) hv j)

theorem moving_time {m r t : ℕ} [NeZero (6 * m * 13)] {χ ω : ℂ}
    (hχ : IsPrimitiveRoot χ (6 * m * 13)) (hω : ω ^ 26 = 1)
    (hr : r ≡ powerIndex t [MOD 26]) : Carries χ (χ ^ r) ω (ω ^ powerIndex t) := by
  have hn : ω ^ (6 * m * 13) = 1 := by
    rw [show 6 * m * 13 = 26 * (3 * m) by omega, pow_mul, hω, one_pow]
  rw [← powers_congruent hω hr]
  exact transported hχ hn r

/-- A single lift transports the whole subset. It fixes ξ, u, v, not just
their orders, and moves only the Fourier root in the displayed transform. -/
theorem fixed_sum {m : ℕ} {ξ ω u v : ℂ} (hm : 0 < m) (hd : ¬ 13 ∣ m)
    (hx : ξ ^ (6 * m) = 1) (hu : u ^ (6 * m) = 1) (hv : v ^ (6 * m) = 1)
    (hω : ω ^ 26 = 1) (S : Finset Time) (q : ℚ)
    (hq : (∑ k ∈ S, transform (lag ξ u v) ω k) = (q : ℂ))
    {t : ℕ} (ht : t < 13) (hne : t ≠ 0) :
    (∑ k ∈ S, transform (lag ξ u v) (ω ^ powerIndex t) k) = (q : ℂ) := by
  have hn : 0 < 6 * m * 13 := by omega
  let : NeZero (6 * m * 13) := ⟨hn.ne'⟩
  obtain ⟨r, hc, h₁, h₂⟩ := lift_indices hd ht hne
  obtain ⟨χ, hχ⟩ : ∃ χ : ℂ, IsPrimitiveRoot χ (6 * m * 13) :=
    ⟨_, Complex.isPrimitiveRoot_exp _ hn.ne'⟩
  have hl := fixed_lag (fixed hχ hx h₁) (fixed hχ hu h₁) (fixed hχ hv h₁)
  have hw := moving_time hχ hω h₂
  refine Carries.rational hn hχ.pow_eq_one hc ?_ q hq
  refine Carries.sum S ?_
  intro k
  unfold transform
  refine Carries.sum Finset.univ ?_
  exact fun h => (hl h).mul ((hw.pow k.val).pow h.val)

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17
