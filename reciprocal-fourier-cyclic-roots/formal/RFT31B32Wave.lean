module

public import RFT31B32Reflect

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

/-- For x=ω^k the same factor x¹⁷ multiplies every reflected wave.
Neither k nor the membership bit at k is permuted. -/
theorem wave_back32 {ω : ℂ} (hω : IsPrimitiveRoot ω 26) (k i : Label) :
    (ω^25)^(k.val*(reflect32 i).val) * (ω^k.val)^17 = ω^(k.val*i.val) := by
  let x := ω^k.val
  have hx : x^26 = 1 := by
    change (ω^k.val)^26 = 1
    rw [← pow_mul, Nat.mul_comm k.val 26, pow_mul, hω.pow_eq_one, one_pow]
  have s : x^(reflect32 i).val * x^i.val = x^17 := by
    rw [← pow_add]
    rcases wraps32 i with h | h
    · rw [h]
    · rw [h]
      change x^(26+17) = x^17
      rw [pow_add,hx,one_mul]
  have e : (ω^25)^k.val = (ω^k.val)^25 := by
    rw [← pow_mul, Nat.mul_comm 25 k.val, pow_mul]
  rw [pow_mul (ω^25), pow_mul ω k.val i.val, e]
  change (x^25)^(reflect32 i).val * x^17 = x^i.val
  rw [← s,← mul_assoc,← mul_pow,← pow_succ,hx,one_pow,one_mul]

theorem ratio_back32 {ω : ℂ} (hω : IsPrimitiveRoot ω 26) (k i j : Label) :
    ω^(k.val*i.val) / ω^(k.val*j.val) =
      (ω^25)^(k.val*(reflect32 i).val) / (ω^25)^(k.val*(reflect32 j).val) := by
  have hn : (ω^k.val)^17 ≠ 0 := pow_ne_zero 17 (pow_ne_zero _ (hω.ne_zero (by decide)))
  rw [← wave_back32 hω k i, ← wave_back32 hω k j,
    div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
  linear_combination ((ω^25)^(k.val*(reflect32 i).val) *
    ((ω^25)^(k.val*(reflect32 j).val))⁻¹) * (mul_inv_cancel₀ hn)

theorem both_back32 (F : Label → Label → ℂ) :
    (∑ i : Label, ∑ j : Label, F (reflect32 i) (reflect32 j)) =
    ∑ i : Label, ∑ j : Label, F i j := by
  calc
    _ = ∑ i : Label, ∑ j : Label, F (reflect32 i) j := by
      apply Finset.sum_congr rfl
      intro i _
      exact Equiv.sum_comp turnBack32 (F (reflect32 i))
    _ = _ := Equiv.sum_comp turnBack32 (fun i => ∑ j : Label, F i j)

end RFT31.OriginalSix.Pilot
