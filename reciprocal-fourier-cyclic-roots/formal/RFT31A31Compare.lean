module

public import RFT31A31Factors

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

open CyclotomicBank OddBanks

/-- Conversion of the rational spike, without changing its sign. -/
theorem spike_scale31 (j : Bool) (A : ℤ) :
    3 * ((sign j * (A : ℚ) / 3) • (1 : ℂ)) = scalar31 (sign j) * (A : ℂ) := by
  rw [Algebra.smul_def, mul_one, mul_comm]
  change scalar31 (sign j * (A : ℚ) / 3) * 3 = _
  have h3 : scalar31 3 = 3 := by norm_num
  rw [← h3, ← map_mul, div_mul_cancel₀ _ (by norm_num : (3 : ℚ) ≠ 0),
    map_mul, map_intCast]

theorem wing_sign31 (u : ℂ) (j : Bool) :
    wing31 u j - wing31 u (!j) = -scalar31 (sign j)*(u^2-u) := by
  cases j <;> simp [wing31,sign]

/-- a and b are the two cubic directions in the given order. S encodes
that order. The same M, X and Z occur in both displayed equations. -/
theorem compare_pair31 {a b D M X Z S A : ℂ} (ab : a+b = -1)
    (ad : a-b = -S*D) (ss : S^2 = 1) (dd : D^2 = -3)
    (e : A+D*(M+(a*X-b*Z))=0)
    (g : A-D*(M+(b*X-a*Z))=0) : 3*(X-M)+S*A=0 := by
  have nd : D ≠ 0 := by
    intro h
    rw [h] at dd
    norm_num at dd
  have plus : 2*A+3*S*(X+Z)=0 := by
    linear_combination e + g - D*(X+Z)*ad + S*(X+Z)*dd
  have minus : D*(2*M-X+Z)=0 := by
    linear_combination e - g - D*(X-Z)*ab
  have diff := (mul_eq_zero.mp minus).resolve_left nd
  linear_combination (S*plus - 3*(X+Z)*ss - 3*diff)/2

/-- Restore the inverse at the literal sign and the inverse thirteenth
root. This also applies when both cubic factors are 1. -/
theorem enter31 {Y a b v A D M C : ℂ} (ε : Bool)
    (hY : Y^13 = 1) (hab : a*b = 1) (nv : v ≠ 0)
    (hv : v = scalar31 (sign ε)*Y*a)
    (h : A+D*(M+(v*C-v⁻¹*star C))=0) :
    A+D*(M+(a*(Y*(scalar31 (sign ε)*C)) -
      b*(Y^12*(scalar31 (sign ε)*star C))))=0 := by
  have hi : v⁻¹ = scalar31 (sign ε)*Y^12*b := by
    apply mul_left_cancel₀ nv
    rw [mul_inv_cancel₀ nv,hv]
    calc
      (1 : ℂ) = (scalar31 (sign ε))^2 * Y^13 * (a*b) := by
        simp only [sign_sq31, hY, hab, one_mul]
      _ = _ := by ring
  rw [hi,hv] at h
  linear_combination h

end RFT31.OriginalSix.Pilot
