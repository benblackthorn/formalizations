module

public import RFT31A30Original

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

/-- Move only the static labels by half a period. Dynamic labels stay
at their original sites. -/
def toggle33 (i : Label) : Label :=
  if p33B.height i = 0 then ⟨(i.val+13)%26, Nat.mod_lt _ (by decide)⟩ else i

theorem twice_toggle33 : ∀ i : Label, toggle33 (toggle33 i) = i := by
  decide

/-- Involutive exchange of the labels in family 33. -/
def switch33 : Label ≃ Label :=
  ⟨toggle33,toggle33,twice_toggle33,twice_toggle33⟩

theorem toggle_data33 : ∀ i : Label,
    p33B.colour i = p30A.colour (toggle33 i) ∧
    ((p30A.height (toggle33 i) = 0 ∧ p33B.height i = 0 ∧
      (13+(toggle33 i).val = i.val ∨ 13+(toggle33 i).val = 26+i.val)) ∨
     (p30A.height (toggle33 i) = 1 ∧ p33B.height i = 1 ∧ toggle33 i = i)) := by
  decide

theorem tap_B33 {w : ℂ} (h : w^26=1) (q z : ℂ) (i : Label) :
    w^i.val * letter p33B q z i =
      w^13*(w^(toggle33 i).val * letter p30A q (w^13*z) (toggle33 i)) := by
  obtain ⟨hc,hh⟩ := toggle_data33 i
  unfold letter
  rw [hc]
  rcases hh with ⟨ha,hb,hw⟩ | ⟨ha,hb,hw⟩
  · rw [ha,hb,zpow_zero,zpow_zero,← mul_assoc (w^13) (w^(toggle33 i).val),← pow_add]
    rcases hw with e|e
    · rw [e]
    · rw [e,pow_add,h,one_mul]
  · rw [ha,hb,zpow_one,zpow_one,hw]
    linear_combination -(w^i.val*q^(p30A.colour i)*z)*h

/-- The common wave factor w¹³ cancels, but a second copy remains
inside the parameter of the A30 wave. -/
theorem wave_B33 {w : ℂ} (h : w^26=1) (q z : ℂ) :
    wave p33B q z w = w^13*wave p30A q (w^13*z) w := by
  let F (i : Label) : ℂ := w^i.val * letter p30A q (w^13*z) i
  change (∑ i : Label, w^i.val * letter p33B q z i) = w^13 * ∑ i : Label, F i
  rw [← Equiv.sum_comp switch33 F, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact tap_B33 h q z i

theorem lag_B33_turn {ω : ℂ} (hω : IsPrimitiveRoot ω 26) (q z : ℂ)
    (k : Label) :
    lagAt p33B q ω z k = lagAt p30A q ω ((ω^k.val)^13*z) k := by
  let w := ω^k.val
  have h : w^26 = 1 := by
    change (ω^k.val)^26 = 1
    rw [← pow_mul, Nat.mul_comm k.val 26, pow_mul, hω.pow_eq_one, one_pow]
  have hi : (w⁻¹)^26=1 := by rw [inv_pow,h,inv_one]
  have eq : (w⁻¹)^13 * z⁻¹ = (w^13*z)⁻¹ := by rw [inv_pow,mul_inv_rev,mul_comm]
  have hw : w^13*(w⁻¹)^13=1 := by
    rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero 13
      (pow_ne_zero k.val (hω.ne_zero (by decide))))]
  rw [positive_product,positive_product,wave_B33 h,wave_B33 hi,
    eq,mul_mul_mul_comm,hw,one_mul]

end RFT31.OriginalSix.Pilot
