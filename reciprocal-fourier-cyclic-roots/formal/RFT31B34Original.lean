module

public import RFT31A34Original

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

/-- On B the static sites keep their original colours and the other
sites add six, with the two heights both −1 in the second case. -/
theorem data_B34 : ∀ i : Label,
    (p34A.height i = 0 ∧ p34B.height i = 0 ∧ p34B.colour i = p34A.colour i) ∨
    (p34A.height i = -1 ∧ p34B.height i = -1 ∧
      p34B.colour i = (p34A.colour i + 6)%12) := by
  decide

theorem letter_B34 {q : ℂ} (hq : IsPrimitiveRoot q 12) (z : ℂ) (i : Label) :
    letter p34B q z i = letter p34A q (-z) i := by
  have colour (j : ℕ) : q^(j%12) = q^j := by
    calc
      _ = q^(j%12) * (q^12)^(j/12) := by rw [hq.pow_eq_one,one_pow,mul_one]
      _ = _ := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
  unfold letter
  rcases data_B34 i with ⟨a,b,c⟩ | ⟨a,b,c⟩
  · simp only [a,b,c,zpow_zero]
  · rw [a,b,c,colour,pow_add,colour_six hq,zpow_neg_one,zpow_neg_one,inv_neg]
    ring

theorem lag_B34 {q : ℂ} (hq : IsPrimitiveRoot q 12) (ω z : ℂ) (k : Label) :
    lagAt p34B q ω z k = lagAt p34A q ω (-z) k := by
  simp only [lagAt,letter_B34 hq]

theorem residual_B34 {q : ℂ} (hq : IsPrimitiveRoot q 12)
    (ω z : ℂ) (S : Mask) (tgt : ℤ) :
    residual p34B q ω z S tgt = residual p34A q ω (-z) S tgt := by
  simp only [residual,lag_B34 hq]

theorem avoids_B34 : Avoids p34B := by
  intro q ω z hq hω hz S hs hl tgt hzero
  obtain ⟨n,hn,e⟩ := hz
  have ht : ∃ m : ℕ, 0<m ∧ (-z)^m=1 := by
    refine ⟨2*n,Nat.mul_pos (by decide) hn,?_⟩
    rw [pow_mul,neg_sq,← pow_mul,Nat.mul_comm 2 n,pow_mul,e,one_pow]
  exact avoids_A34 q ω (-z) hq hω ht S hs hl tgt
    ((residual_B34 hq ω z S tgt).symm.trans hzero)

end RFT31.OriginalSix.Pilot
