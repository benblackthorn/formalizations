module

public import RFT31A35Original

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

/-- The reflection constant is 6. Only the nonstatic colour
receives a half turn, and only its height changes sign. -/
def reflect35 (i : Label) : Label :=
  ⟨(32-i.val)%26,Nat.mod_lt _ (by decide)⟩

theorem twice35 : ∀ i : Label, reflect35 (reflect35 i) = i := by
  decide

/-- Involutive reflection of the labels in family 35. -/
def mirror35 : Label ≃ Label :=
  ⟨reflect35,reflect35,twice35,twice35⟩

theorem data_B35 : ∀ i : Label,
    ((reflect35 i).val+i.val=6 ∨ (reflect35 i).val+i.val=26+6) ∧
    ((p35B.height i = 0 ∧ p35A.height (reflect35 i) = 0 ∧
      p35B.colour i = p35A.colour (reflect35 i)) ∨
     (p35B.height i = 1 ∧ p35A.height (reflect35 i) = -1 ∧
      p35B.colour i = (p35A.colour (reflect35 i) + 6)%12)) := by
  decide

theorem letter_B35 {q : ℂ} (hq : IsPrimitiveRoot q 12) (z : ℂ) (i : Label) :
    letter p35B q z i = letter p35A q (-z)⁻¹ (reflect35 i) := by
  have colour (j : ℕ) : q^(j%12)=q^j := by
    calc
      _ = q^(j%12) * (q^12)^(j/12) := by rw [hq.pow_eq_one,one_pow,mul_one]
      _ = _ := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
  unfold letter
  rcases (data_B35 i).2 with ⟨a,b,c⟩ | ⟨a,b,c⟩
  · simp only [a,b,c,zpow_zero]
  · rw [a,b,c,colour,pow_add,colour_six hq,zpow_one,zpow_neg_one,inv_inv]
    ring

theorem wave_B35 {q w : ℂ} (hq : IsPrimitiveRoot q 12) (hw : w^26=1) (z : ℂ) :
    wave p35B q z w = w^6 * wave p35A q (-z)⁻¹ w⁻¹ := by
  let F (i : Label) : ℂ := (w⁻¹)^i.val * letter p35A q (-z)⁻¹ i
  change (∑ i : Label, w^i.val * letter p35B q z i) = w^6 * ∑ i : Label, F i
  rw [← Equiv.sum_comp mirror35 F,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change w^i.val * letter p35B q z i =
    w^6 * ((w⁻¹)^(reflect35 i).val * letter p35A q (-z)⁻¹ (reflect35 i))
  rw [letter_B35 hq,complement35 hw (data_B35 i).1,mul_assoc]

end RFT31.OriginalSix.Pilot
