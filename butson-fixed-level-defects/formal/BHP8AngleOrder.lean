module

public import Mathlib.Analysis.Complex.Basic

public section

/- Adjacent numerators of z^n+z^(-n). For q a multiple of 3
   and p coprime to 3, the second component never vanishes mod 3. -/
namespace Butson.EightMoment.Rotation.Circles

/-- Consecutive terms of the integral recurrence for the scaled reciprocal power sums. -/
def pair (p q : ℤ) : ℕ → ℤ × ℤ
  | 0 => (2,p)
  | n+1 => let x := pair p q n; (x.2,p*x.2 - q^2*x.1)

private theorem obstruction (p q a b k : ℤ) (hp : p*a+3*b=1) (hq : q=3*k)
    (n : ℕ) (w : ℤ) : (pair p q n).2 ≠ 3*w := by
  induction n generalizing w with
  | zero =>
    intro h
    change p = 3*w at h
    have e : 3*(w*a+b) = 1 := by rw [← hp,h]; ring
    generalize w*a+b = u at e
    omega
  | succ n ih =>
    intro h
    let x := (pair p q n).2
    let y := (pair p q n).1
    change p*x-q^2*y = 3*w at h
    apply ih (a*(w+k*q*y)+b*x)
    change x = _
    calc
      x = (p*a+3*b)*x := by rw [hp,one_mul]
      _ = a*(p*x-q^2*y)+a*q*q*y+3*b*x := by ring
      _ = 3*(a*(w+k*q*y)+b*x) := by rw [h,hq]; ring

/-- Sum of the `n`th powers of a phase and its inverse. -/
noncomputable def wave (z : ℂ) (n : ℕ) : ℂ := z^n+(z⁻¹)^n

private theorem recurrence {z : ℂ} (hz : z ≠ 0) (n : ℕ) :
    wave z (n+2) + wave z n = (z+z⁻¹)*wave z (n+1) := by
  unfold wave
  rw [pow_succ z (n+1),pow_succ (z⁻¹) (n+1),pow_succ z n,pow_succ (z⁻¹) n]
  calc
    _ = z^n*z*z+(z⁻¹)^n*z⁻¹*z⁻¹+(z*z⁻¹)*(z^n+(z⁻¹)^n) := by
      rw [mul_inv_cancel₀ hz,one_mul]
    _ = _ := by ring

private theorem numerator (p q : ℤ) {z : ℂ} (hz : z ≠ 0)
    (h : (q : ℂ)*(z+z⁻¹) = (p : ℂ)) (n : ℕ) :
    ((pair p q n).1 : ℂ) = (q : ℂ)^n*wave z n ∧
    ((pair p q n).2 : ℂ) = (q : ℂ)^(n+1)*wave z (n+1) := by
  induction n with
  | zero =>
    constructor
    · norm_num [pair,wave]
    · simpa only [pair,wave,Nat.zero_add,pow_one] using h.symm
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    change ((p*(pair p q n).2-q^2*(pair p q n).1 : ℤ) : ℂ) = _
    rw [Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_pow,ih.1,ih.2,← h]
    calc
      _ = (q : ℂ)^(n+2)*((z+z⁻¹)*wave z (n+1)-wave z n) := by
        rw [pow_succ (q : ℂ) (n+1),pow_succ (q : ℂ) n]
        ring
      _ = _ := by rw [← recurrence hz,add_sub_cancel_right]

private theorem exclude_order (p q a b k : ℤ) (hp : p*a+3*b=1) (hq : q=3*k)
    {z : ℂ} (hz : z ≠ 0) (h : (q : ℂ)*(z+z⁻¹) = (p : ℂ)) (n : ℕ) :
    z^(n+1) ≠ 1 := by
  intro bad
  have good : (z⁻¹)^(n+1) = 1 := by
    have u : z^(n+1)*(z⁻¹)^(n+1) = 1 := by rw [← mul_pow,mul_inv_cancel₀ hz,one_pow]
    rwa [bad,one_mul] at u
  have e : ((pair p q n).2 : ℂ) = ((3*(k*q^n*2) : ℤ) : ℂ) := by
    rw [(numerator p q hz h n).2,wave,bad,good,pow_succ,hq]
    simp only [Int.cast_mul,Int.cast_pow]
    norm_num; ring
  exact obstruction p q a b k hp hq n (k*q^n*2) (Int.cast_injective e)

theorem nontorsion {z : ℂ} (hz : z ≠ 0)
    (h : z+z⁻¹ = -4/3 ∨ z+z⁻¹ = -14/9) (n : ℕ) : z^(n+1) ≠ 1 := by
  rcases h with h | h
  · refine exclude_order (-4) 3 (-1) (-1) 1 (by decide) (by decide) hz ?_ n
    rw [h]
    norm_num
  · refine exclude_order (-14) 9 1 5 3 (by decide) (by decide) hz ?_ n
    rw [h]
    norm_num

theorem nontorsion_fourth {z : ℂ} (hz : z ≠ 0)
    (h : z+z⁻¹ = -4/3) (n : ℕ) : (z^4)^(n+1) ≠ 1 := by
  rw [← pow_mul,show 4*(n+1) = (4*n+3)+1 by omega]
  exact nontorsion hz (Or.inl h) (4*n+3)

end Butson.EightMoment.Rotation.Circles
