module

public import RFT31OriginalSixLetters
public import RFT31OddCommutation

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

open CyclotomicBank OddBanks

/-- Frequency is paired antipodally: 2a, 2a+13 mod 26. -/
@[expose] def frequency : (Slot × Bool) ≃ Label where
  toFun p := ⟨(2*p.1.val + (if p.2 then 13 else 0)) % 26, Nat.mod_lt _ (by norm_num)⟩
  invFun k := (⟨(7*k.val) % 13, Nat.mod_lt _ (by norm_num)⟩, k.val % 2 == 1)
  left_inv := by
    rintro ⟨i,b⟩
    fin_cases i <;> cases b <;> rfl
  right_inv := by
    intro k
    fin_cases k <;> rfl

/-- Product of the slot and the integer multiplier modulo thirteen. -/
@[expose] def slotAt (b : Slot) (i : ℕ) : Slot :=
  ⟨(b.val * i) % 13, Nat.mod_lt _ (by norm_num)⟩

/-- Indicator of the specified frequency label in the mask. -/
@[expose] def bit (S : Mask) (b : Slot) (i : ℕ) (l : Bool) : ℚ :=
  if frequency (slotAt b i, l) ∈ S then 1 else 0

/-- Difference of the two membership bits at the scaled slot. -/
@[expose] def diff (S : Mask) (b : Slot) (i : ℕ) : ℚ :=
  bit S b i false - bit S b i true

/-- Six antisymmetric differences of the membership imbalances. -/
@[expose] def oddBits (S : Mask) (b : Slot) : Six :=
  let f := diff S b
  ⟨f 1 - f 12, f 2 - f 11, f 3 - f 10, f 4 - f 9, f 5 - f 8, f 6 - f 7⟩

/-- The negative sign is essential: U at y² uses nonsquares. -/
@[expose] def paley (S : Mask) (b : Slot) : ℚ :=
  let s : ℕ → ℚ := fun i => bit S b i false + bit S b i true
  show ℚ from -(s 1 - s 2 + s 3 + s 4 - s 5 - s 6 - s 7 - s 8 + s 9 + s 10 - s 11 + s 12)

/-- Signed third of the rationalized target imbalance. -/
@[expose] def cut (S : Mask) (tgt : ℤ) (j : Bool) : ℚ :=
  sign j * (mass S tgt : ℚ) / 3

theorem cut_ne (S : Mask) (tgt : ℤ) (hs : 0 < S.card)
    (hl : S.card < 26) (j : Bool) : cut S tgt j ≠ 0 := by
  have hm : (mass S tgt : ℚ) ≠ 0 := by exact_mod_cast mass_ne S tgt hs hl
  have hj : sign j ≠ 0 := by cases j <;> norm_num [sign]
  exact div_ne_zero (mul_ne_zero hj hm) (by norm_num)

/-- The last normalized equality of P31/A §3 after multiplication by εy.
The b-index is the original nonzero 13-part of v=q³z. This lemma even holds
at b=0 as an identity of banks, but asserts no conductor classification. -/
theorem last_A31 {y : ℂ} (hy : IsPrimitiveRoot y 13)
    (S : Mask) (tgt : ℤ) (hs : 0 < S.card) (hl : S.card < 26)
    (b : Slot) (ε j : Bool) :
    y * value y (lhs (sign ε * paley S b) (times (sign ε) (nu31 (oddBits S b)))) ≠
      value y (odd (mu31 (oddBits S b))) - cut S tgt j • (1 : ℂ) :=
  impossible31 hy (oddBits S b) ε (sign ε * paley S b) (cut_ne S tgt hs hl j)

end RFT31.OriginalSix.Pilot
