module

public import RFT31A30Slope

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

/-- Substitution in one quadratic with unchanged coefficients. -/
theorem move30 {N a : ℕ} (hn : 0 < N) (ha : Nat.Coprime a N)
    {y v : ℂ} (hy : y^N=1) (hv : v^N=1) (S : Mask) (A : ℤ)
    (same : slope30 (y^a) S = slope30 y S)
    (h : root31 (slope30 y S) (A : ℂ) (-(slope30 y S)) v) :
    root31 (slope30 y S) (A : ℂ) (-(slope30 y S)) (v^a) := by
  unfold root31 at h ⊢
  refine substitute31 hn ha ?_ h
  intro z w roots
  have fc := slope_path30 (roots y hy) S
  rw [same] at fc
  have fv := roots v hv
  have fA := Path31.int (z:=z) (w:=w) A
  exact ((fc.mul (fv.pow 2)).add (fA.mul fv)).add fc.neg

/-- The first descent only uses powers fixing y, and keeps the exact
middle coefficient A. In particular C=0 is not divided out. -/
theorem order30 {y v : ℂ} (hy : y^13=1)
    (tv : ∃ n : ℕ, 0 < n ∧ v^n=1) (S : Mask)
    {A : ℤ} (hA : (A : ℂ) ≠ 0)
    (h : root31 (slope30 y S) (A : ℂ) (-(slope30 y S)) v) :
    v^78=1 := by
  obtain ⟨n,hn,hv⟩ := actual_order31 tv
  have hfix : fixed31 n v := by
    refine ⟨_,_,_,hA,h,?_⟩
    intro s hs unit
    have cop : Nat.Coprime (1+s) (39*n) := (next_unit31 hs).mul_right unit
    have h39 : y^39=1 := by
      change y^(13*3)=1
      rw [pow_mul, hy, one_pow]
    have ey : y^(39*n)=1 := by rw [pow_mul, h39, one_pow]
    have ev : v^(39*n)=1 := by
      rw [Nat.mul_comm 39 n, pow_mul, hv.pow_eq_one, one_pow]
    have held : y^(1+s)=y := by
      obtain ⟨k,hk⟩ := hs
      rw [hk, pow_add, pow_one, pow_mul, h39, one_pow, mul_one]
    exact move30 (Nat.mul_pos (by decide : 0 < 39) hn) cop ey ev S A
      (by rw [held]) h
  exact (hv.pow_eq_one_iff_dvd 78).mpr (fixed_divides31 hn hv hfix)

/-- A single unit of ℤ/78 acts by the cubic orbit on the 13th roots.
It fixes the actual signed coefficient even if S has no symmetry. -/
theorem second_root30 {y v : ℂ} (hy : y^13=1) (hv : v^78=1)
    (S : Mask) (A : ℤ)
    (h : root31 (slope30 y S) (A : ℂ) (-(slope30 y S)) v) :
    root31 (slope30 y S) (A : ℂ) (-(slope30 y S)) (v^29) := by
  have ey : y^78=1 := by
    change y^(13*6)=1
    rw [pow_mul,hy,one_pow]
  have e : y^29=y^3 := by
    change y^(13*2+3)=y^3
    rw [pow_add,pow_mul,hy,one_pow,one_mul]
  exact move30 (a:=29) (by decide : 0 < 78) (by decide) ey hv S A
    (by rw [e]; exact cubic_slope30 hy S) h

end RFT31.OriginalSix.Pilot
