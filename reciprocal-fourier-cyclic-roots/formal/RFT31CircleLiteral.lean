module

public import RFT31CircleStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle

open CongruenceTorus CongruenceTorus.Indexed Amplitude

variable {n : ℕ} [NeZero n]

/-- Initial letter times the parameter raised to the signed height. -/
noncomputable abbrev original (c : ZMod n → ℂ) (h : ZMod n → ℤ) (t : ℂ)
    (j : ZMod n) : ℂ := c j * t ^ h j

/-- Every height lies between the base and the base plus the width. -/
@[expose] def interval (h : ZMod n → ℤ) (k : ℤ) (r : ℕ) : Prop :=
  ∀ j, k ≤ h j ∧ h j ≤ k + r

/-- Chart with natural heights obtained by subtracting the base. -/
abbrev centered (c : ZMod n → ℂ) (h : ZMod n → ℤ) (k : ℤ) : Chart n :=
  ⟨c, fun j => (h j - k).toNat⟩

/-- Literal signed heights. Neither height zero nor a common offset
between the two presentations is required. -/
@[expose] def printedTest : Prop :=
  ∀ (c d : ZMod 26 → ℂ) (h l : ZMod 26 → ℤ) (i k : ℤ),
    (∀ j, c j ^ 6 = 1) → (∀ j, d j ^ 6 = 1) → interval h i 2 → interval l k 2 →
    (∀ z : ℂ, z ^ 6 = 1 → mating (original c h z) (original d l z)) →
    ∀ t : ℂ, IsOfFinOrder t →
      (mateFibre (original c h t)).Finite ∧ (mateFibre (original d l t)).Finite

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle
