module

public import RFT31A31Cubic

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

open CyclotomicBank

/-- All three coefficients are held fixed by the same exponent.
Nothing in this lemma requires gcd(n,39)=1. -/
theorem unit_power31 {u η v : ℂ} (hu : u^3 = 1) (he : η^13 = 1)
    {A : ℤ} (m c : Bank) {n : ℕ} (hn : 0 < n) (hv : v^n = 1)
    {s : ℕ} (hs : 39 ∣ s) (unit : Nat.Coprime (1+s) n)
    (base : root31 ((u^2-u)*value η c)
      ((A : ℂ)+(u^2-u)*value η m) (-((u^2-u)*star (value η c))) v) :
    root31 ((u^2-u)*value η c)
      ((A : ℂ)+(u^2-u)*value η m) (-((u^2-u)*star (value η c))) (v^(1+s)) := by
  have cop : Nat.Coprime (1+s) (39*n) := (next_unit31 hs).mul_right unit
  unfold root31 at base ⊢
  refine substitute31 (Nat.mul_pos (by decide : 0 < 39) hn) cop ?_ base
  intro z w roots
  have fixed (x : ℂ) (hx : x^39 = 1) : Path31 z w x x := by
    have hN : x^(39*n) = 1 := by rw [pow_mul, hx, one_pow]
    have hf : x^(1+s) = x := by
      obtain ⟨k,hk⟩ := hs
      rw [hk, pow_add, pow_one, pow_mul, hx, one_pow, mul_one]
    have hx' := roots x hN
    rw [hf] at hx'
    exact hx'
  have fu := fixed u (by
    change u^(3*13) = 1
    rw [pow_mul, hu, one_pow])
  have fe := fixed η (by
    change η^(13*3) = 1
    rw [pow_mul, he, one_pow])
  have fv := roots v (by rw [Nat.mul_comm 39 n, pow_mul, hv, one_pow])
  have fd := (fu.pow 2).sub fu
  have fa := fd.mul (fe.bank c)
  have fb := (Path31.int (z:=z) (w:=w) A).add (fd.mul (fe.bank m))
  have fc := (fd.mul (fe.star_bank he c)).neg
  exact ((fa.mul (fv.pow 2)).add (fb.mul fv)).add fc

theorem phase_order31 {u η v : ℂ} (hu : u^3 = 1) (he : η^13 = 1)
    (nv : v ≠ 0) (tv : ∃ k : ℕ, 0 < k ∧ v^k = 1)
    {A : ℤ} (hA : A ≠ 0) (m c : Bank)
    (h : (A : ℂ) + (u^2-u)*(value η m +
      (v*value η c - v⁻¹*star (value η c))) = 0) : v^78 = 1 := by
  obtain ⟨n,hn,hv⟩ := actual_order31 tv
  have base := from_phase31 nv h
  have fix : fixed31 n v := by
    refine ⟨_,_,_,middle_ne31 hu he hA m,base,?_⟩
    intro s hs unit
    exact unit_power31 hu he m c hn hv.pow_eq_one hs unit base
  exact (hv.pow_eq_one_iff_dvd 78).mpr (fixed_divides31 hn hv fix)

end RFT31.OriginalSix.Pilot
