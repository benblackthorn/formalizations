module

public import RFT31A32Original

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

/-- The original 26 positions are read in reverse starting at 17.
This swaps the two entries of every adjacent signed pair. -/
def reflect32 (i : Label) : Label := ⟨(43-i.val)%26, Nat.mod_lt _ (by decide)⟩

theorem wraps32 (i : Label) :
    (reflect32 i).val+i.val = 17 ∨ (reflect32 i).val+i.val = 43 := by
  have hi : i.val < 26 := i.isLt
  change (43-i.val)%26+i.val = 17 ∨ (43-i.val)%26+i.val = 43
  omega

theorem twice32 (i : Label) : reflect32 (reflect32 i) = i := by
  have h := wraps32 i
  have g := wraps32 (reflect32 i)
  have h₁ : i.val < 26 := i.isLt
  have h₂ : (reflect32 (reflect32 i)).val < 26 := (reflect32 (reflect32 i)).isLt
  apply Fin.ext
  omega

/-- Involutive reflection of the labels in family 32. -/
@[expose] def turnBack32 : Label ≃ Label :=
  ⟨reflect32,reflect32,twice32,twice32⟩

/-- The only literal table check is on single sites, not on masks.
The two height pairs are (0,0) and (−1,1) in A,B order. -/
theorem mirror_data32 : ∀ i : Label,
    p32B.colour i = (7*p32A.colour (reflect32 i))%12 ∧
      ((p32A.height (reflect32 i) = 0 ∧ p32B.height i = 0) ∨
       (p32A.height (reflect32 i) = -1 ∧ p32B.height i = 1)) := by
  decide

theorem mirror_letter32 {q : ℂ} (hq : IsPrimitiveRoot q 12) (z : ℂ) (i : Label) :
    letter p32B q z i = letter p32A (q^7) z⁻¹ (reflect32 i) := by
  have cyc (a : ℕ) : q^(a%12) = q^a := by
    calc
      _ = q^(a%12) * (q^12)^(a/12) := by rw [hq.pow_eq_one,one_pow,mul_one]
      _ = _ := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
  obtain ⟨hc,hh⟩ := mirror_data32 i
  unfold letter
  rw [hc,cyc,← pow_mul]
  rcases hh with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> simp [ha,hb]

end RFT31.OriginalSix.Pilot
