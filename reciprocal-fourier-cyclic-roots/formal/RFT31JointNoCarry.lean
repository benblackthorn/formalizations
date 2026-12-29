module

public import RFT31TriCounts
public import RFT31JointRadix

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.JointNine

/-- An integer between zero and 54 inclusive. -/
abbrev small (z : ℤ) := 0 ≤ z ∧ z ≤ 54

theorem rem_bound (v : Phase → ℤ) (hv : ∀ d, small (v d)) :
    -modulus64 < remSix v ∧ remSix v < modulus64 := by
  have h0 := hv 0
  have h1 := hv 1
  have h2 := hv 2
  have h3 := hv 3
  have h4 := hv 4
  have h5 := hv 5
  have h6 := hv 6
  have h7 := hv 7
  have h8 := hv 8
  unfold small at h0 h1 h2 h3 h4 h5 h6 h7 h8
  unfold remSix modulus64
  omega

theorem divisible_small (r : ℤ) (hb : -modulus64 < r ∧ r < modulus64)
    (hd : modulus64 ∣ r) : r = 0 := by
  obtain ⟨t, ht⟩ := hd
  unfold modulus64 at hb ht
  omega

theorem peel {a b t : ℤ} (ha : small a) (hb : small b)
    (he : a - b + 64 * t = 0) : a = b ∧ t = 0 := by
  unfold small at ha hb
  omega

theorem unwind (v : Phase → ℤ) (hv : ∀ d, small (v d)) (hr : remSix v = 0) :
    TripleTrace.flatSix v ∧ v 3 = v 0 ∧ v 6 = v 0 := by
  unfold remSix at hr
  obtain ⟨h0, r1⟩ := peel (hv 0) (hv 6) hr
  obtain ⟨h1, r2⟩ := peel (hv 1) (hv 7) r1
  obtain ⟨h2, r3⟩ := peel (hv 2) (hv 8) r2
  obtain ⟨h3, r4⟩ := peel (hv 3) (hv 6) r3
  obtain ⟨h4, r5⟩ := peel (hv 4) (hv 7) r4
  have h5 : v 5 = v 8 := sub_eq_zero.mp r5
  exact ⟨⟨h4.trans h1.symm, h1.symm, h5.trans h2.symm, h2.symm⟩,
    h3.trans h0.symm, h0.symm⟩

theorem no_carry (v : Phase → ℤ) (hv : ∀ d, small (v d))
    (he : horner v % modulus64 = 0) :
    TripleTrace.flatSix v ∧ v 3 = v 0 ∧ v 6 = v 0 := by
  apply unwind v hv
  apply divisible_small _ (rem_bound v hv)
  have hh : modulus64 ∣ horner v := Int.dvd_iff_emod_eq_zero.mpr he
  rw [monic] at hh
  obtain ⟨n, hn⟩ := hh
  refine ⟨n - (v 6 + 64 * (v 7 + 64 * v 8)), ?_⟩
  rw [mul_sub, ← hn, add_sub_cancel_right]

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.JointNine
