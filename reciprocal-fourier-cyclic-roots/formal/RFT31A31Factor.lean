module

public import RFT31A31Parabola
public import Mathlib.Data.Nat.Prime.Defs

public section

namespace RFT31.OriginalSix.Pilot

/-- Pick one prime beyond 78. Multiplying n/p by the complementary
factor L fixes both orders 3 and 13, without killing its p-part. -/
theorem excess31 {n : ℕ} (hn : 0 < n) (bad : ¬ n ∣ 78) :
    ∃ p t L : ℕ, p.Prime ∧ 0 < t ∧ n = t*p ∧ 39 ∣ t*L ∧
      L.Coprime p ∧ (p ≤ 3 → p ∣ t) := by
  let d := Nat.gcd n 78
  obtain ⟨m, hm⟩ : d ∣ n := Nat.gcd_dvd_left n 78
  have h1 : m ≠ 1 := by
    intro he
    have ho : n = d := by simpa only [he, mul_one] using hm
    apply bad
    rw [ho]
    exact Nat.gcd_dvd_right n 78
  obtain ⟨p,hp,r,hr⟩ := Nat.exists_prime_and_dvd h1
  let t := d*r
  have hnt : n = t*p := by
    calc
      n = d*m := hm
      _ = (d*r)*p := by rw [hr]; ring
  have ht : 0 < t := by
    by_contra h
    have he : t = 0 := by omega
    rw [he, zero_mul] at hnt
    omega
  have pn : p ∣ n := ⟨t, hnt.trans (Nat.mul_comm _ _)⟩
  have repeated (h : p ∣ 78) : p ∣ t := by
    have hd : p ∣ d := Nat.dvd_gcd pn h
    exact dvd_trans hd (show d ∣ t from ⟨r,rfl⟩)
  have small (h : p ≤ 3) : p ∣ t := by
    apply repeated
    have h2 := hp.two_le
    rcases (show p = 2 ∨ p = 3 by omega) with h'|h' <;> rw [h'] <;> decide
  by_cases e3 : p = 3
  · have h : 3 ∣ t := by
      have h' := small (by omega)
      rw [e3] at h'
      exact h'
    obtain ⟨w,hw⟩ := h
    refine ⟨p,t,13,hp,ht,hnt,⟨w,?_⟩,?_,small⟩
    · rw [hw]; ring
    · rw [e3]; decide
  by_cases e13 : p = 13
  · have h : 13 ∣ t := by
      have h' := repeated (by rw [e13]; decide)
      rw [e13] at h'
      exact h'
    obtain ⟨w,hw⟩ := h
    refine ⟨p,t,3,hp,ht,hnt,⟨w,?_⟩,?_,small⟩
    · rw [hw]; ring
    · rw [e13]; decide
  have cop : p.Coprime 39 := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    rcases hp.dvd_mul.mp (show p ∣ 3*13 from h) with h'|h'
    · exact e3 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp h')
    · exact e13 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13)).mp h')
  exact ⟨p,t,39,hp,ht,hnt,⟨t,Nat.mul_comm t 39⟩,cop.symm,small⟩

end RFT31.OriginalSix.Pilot
