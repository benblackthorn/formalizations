module

public import RFT31B33Labels

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

theorem turns35 {ω : ℂ} (hω : IsPrimitiveRoot ω 26) (k : Label) :
    (ω^k.val)^26=1 := by
  rw [← pow_mul,Nat.mul_comm k.val 26,pow_mul,hω.pow_eq_one,one_pow]

theorem complement35 {w : ℂ} (hw : w^26=1)
    {m n a : ℕ} (h : m+n=a ∨ m+n=26+a) :
    w^n = w^a*(w⁻¹)^m := by
  have nw : w ≠ 0 := by
    intro e
    rw [e] at hw
    norm_num at hw
  have r : w^m*w^n=w^a := by
    rw [← pow_add]
    rcases h with u|u
    · rw [u]
    · rw [u,pow_add,hw,one_mul]
  apply mul_left_cancel₀ (pow_ne_zero m nw)
  rw [r,inv_pow,mul_left_comm (w^m) (w^a),mul_inv_cancel₀ (pow_ne_zero m nw),mul_one]

/-- The same phase must cancel in the second wave with all three
inputs inverted. No change of the original frequency label k. -/
theorem phase_lag35 {r s : Literal} {q ω z v : ℂ} (hω : IsPrimitiveRoot ω 26)
    (k : Label) (N : ℕ)
    (a : wave r q z (ω^k.val) =
      (ω^k.val)^N * wave s q v ((ω^k.val)⁻¹))
    (b : wave r q⁻¹ z⁻¹ ((ω^k.val)⁻¹) =
      ((ω^k.val)⁻¹)^N * wave s q⁻¹ v⁻¹ (((ω^k.val)⁻¹)⁻¹)) :
    lagAt r q ω z k = lagAt s q (ω^25) v k := by
  have h : ω^25 = ω⁻¹ := by
    apply mul_left_cancel₀ (hω.ne_zero (by decide))
    rw [← pow_succ',hω.pow_eq_one,mul_inv_cancel₀ (hω.ne_zero (by decide))]
  have e : (ω^25)^k.val=(ω^k.val)⁻¹ := by rw [h,inv_pow]
  have f : (ω^k.val)^N*((ω^k.val)⁻¹)^N=1 := by
    rw [inv_pow,mul_inv_cancel₀ (pow_ne_zero N (pow_ne_zero k.val (hω.ne_zero (by decide))))]
  rw [positive_product,positive_product,e,a,b,mul_mul_mul_comm,f,one_mul]

end RFT31.OriginalSix.Pilot
