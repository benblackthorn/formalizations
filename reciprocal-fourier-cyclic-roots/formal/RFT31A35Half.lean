module

public import RFT31Turn35

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

/-- On input i in row [5].W[0], select −i+13 on the static
sites and −i otherwise, in row [4].W[0]. The inverse tests [4].V[0]. -/
def pull35 (r : Literal) (i : Label) : Label :=
  ⟨((if r.height i = 0 then 39 else 26)-i.val)%26,Nat.mod_lt _ (by decide)⟩

/-- Label permutation relating the words of families 35 and 34. -/
def toward34 : Label ≃ Label where
  toFun := pull35 p35A
  invFun := pull35 p34A
  left_inv := by change ∀ i : Label, pull35 p34A (pull35 p35A i) = i; decide
  right_inv := by change ∀ i : Label, pull35 p35A (pull35 p34A i) = i; decide

theorem data_A35 : ∀ i : Label,
    p35A.colour i = p34A.colour (pull35 p35A i) ∧
    ((p35A.height i = 0 ∧ p34A.height (pull35 p35A i) = 0 ∧
      ((pull35 p35A i).val+i.val=13 ∨ (pull35 p35A i).val+i.val=26+13)) ∨
     (p35A.height i = -1 ∧ p34A.height (pull35 p35A i) = -1 ∧
      ((pull35 p35A i).val+i.val=0 ∨ (pull35 p35A i).val+i.val=26+0))) := by
  decide

theorem tap_A35 {w : ℂ} (h : w^26=1) (q z : ℂ) (i : Label) :
    w^i.val * letter p35A q z i =
      w^13*((w⁻¹)^(pull35 p35A i).val * letter p34A q (w^13*z) (pull35 p35A i)) := by
  obtain ⟨hc,hh⟩ := data_A35 i
  unfold letter
  rw [hc]
  rcases hh with ⟨ha,hb,hw⟩ | ⟨ha,hb,hw⟩
  · rw [ha,hb,zpow_zero,zpow_zero,complement35 h hw]
    ring
  · have nw : w ≠ 0 := by
      intro e
      rw [e] at h
      norm_num at h
    rw [ha,hb,zpow_neg_one,zpow_neg_one,complement35 h hw,pow_zero,one_mul,mul_inv_rev]
    linear_combination -((w⁻¹)^(pull35 p35A i).val *
      q^(p34A.colour (pull35 p35A i))*z⁻¹)*mul_inv_cancel₀ (pow_ne_zero 13 nw)

theorem wave_A35 {w : ℂ} (h : w^26=1) (q z : ℂ) :
    wave p35A q z w = w^13*wave p34A q (w^13*z) w⁻¹ := by
  let F (i : Label) : ℂ := (w⁻¹)^i.val * letter p34A q (w^13*z) i
  change (∑ i : Label, w^i.val * letter p35A q z i) = w^13 * ∑ i : Label, F i
  rw [← Equiv.sum_comp toward34 F,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact tap_A35 h q z i

theorem lag_A35_turn {ω : ℂ} (hω : IsPrimitiveRoot ω 26) (q z : ℂ) (k : Label) :
    lagAt p35A q ω z k = lagAt p34A q (ω^25) ((ω^k.val)^13*z) k := by
  have h := turns35 hω k
  have hi : ((ω^k.val)⁻¹)^26=1 := by rw [inv_pow,h,inv_one]
  refine phase_lag35 hω k 13 (wave_A35 h q z) ?_
  have e : ((ω^k.val)⁻¹)^13*z⁻¹ = ((ω^k.val)^13*z)⁻¹ := by
    rw [inv_pow,mul_inv_rev,mul_comm]
  rw [wave_A35 hi,e]

end RFT31.OriginalSix.Pilot
