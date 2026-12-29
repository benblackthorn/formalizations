module

public import RFT31A31Conductor

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

/-- The original 26 positions are read in reverse starting at 3.
This swaps the two entries of every adjacent signed pair. -/
@[expose] def reflect31 (i : Label) : Label := ⟨(29-i.val)%26, Nat.mod_lt _ (by decide)⟩

theorem wraps31 (i : Label) :
    (reflect31 i).val+i.val = 3 ∨ (reflect31 i).val+i.val = 29 := by
  have hi : i.val < 26 := i.isLt
  change (29-i.val)%26+i.val = 3 ∨ (29-i.val)%26+i.val = 29
  omega

theorem twice31 (i : Label) : reflect31 (reflect31 i) = i := by
  have h := wraps31 i
  have g := wraps31 (reflect31 i)
  have h₁ : i.val < 26 := i.isLt
  have h₂ : (reflect31 (reflect31 i)).val < 26 := (reflect31 (reflect31 i)).isLt
  apply Fin.ext
  omega

/-- Involutive reflection of the labels in family 31. -/
@[expose] def turnBack31 : Label ≃ Label :=
  ⟨reflect31,reflect31,twice31,twice31⟩

/-- The only literal table check is on single sites, not on masks.
The two height pairs are (0,0) and (−1,1) in A,B order. -/
theorem mirror_data31 : ∀ i : Label,
    p31B.colour i = (7*p31A.colour (reflect31 i))%12 ∧
      ((p31A.height (reflect31 i) = 0 ∧ p31B.height i = 0) ∨
       (p31A.height (reflect31 i) = -1 ∧ p31B.height i = 1)) := by
  decide

theorem mirror_letter31 {q : ℂ} (hq : IsPrimitiveRoot q 12) (z : ℂ) (i : Label) :
    letter p31B q z i = letter p31A (q^7) z⁻¹ (reflect31 i) := by
  have cyc (a : ℕ) : q^(a%12) = q^a := by
    calc
      _ = q^(a%12) * (q^12)^(a/12) := by rw [hq.pow_eq_one,one_pow,mul_one]
      _ = _ := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
  obtain ⟨hc,hh⟩ := mirror_data31 i
  unfold letter
  rw [hc,cyc,← pow_mul]
  rcases hh with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> simp [ha,hb]

end RFT31.OriginalSix.Pilot
