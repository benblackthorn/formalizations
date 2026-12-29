module

public import RFT31MinorStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed

variable {n : ℕ} [NeZero n]

/-- Equal-profile exponent 0, alphabet exponent 3. Mates themselves
are not restricted to the ternary alphabet. -/
@[expose] def atLength (m : ℕ) [NeZero m] : Prop :=
  ∀ A B : ZMod m → ℂ, fixedOrder A 3 → fixedOrder B 3 → mating A B →
    controlled (mateFibre A) 0 3

/-- The accepted ternary premises imply both original fixed-shore
conclusions. There is no roster, graph, or local conductor premise. -/
@[expose] def through44 : Prop :=
  ∀ (m : ℕ) [NeZero m], m ≤ 44 →
    ∀ A B : ZMod m → ℂ, fixedOrder A 3 → fixedOrder B 3 → mating A B →
      controlled (mateFibre A) 0 3 ∧ controlled (mateFibre B) 0 3

/-- Qualitative part, written without the indexing on the quantitative
certificate. The variable x can use roots of any finite orders. -/
@[expose] def ternaryBullet : Prop :=
  ∀ (m : ℕ) [NeZero m], m ≤ 44 →
    ∀ A B : ZMod m → ℂ, (∀ j, A j ^ 3 = 1) → (∀ j, B j ^ 3 = 1) →
      (∀ h : ZMod m, h ≠ 0 → lag A h + lag B h = -2) →
        (mateFibre A).Finite ∧ (mateFibre B).Finite

/-- The obstruction for one actual profile. The row carrying the
putative heights is the arbitrary mate, not the given ternary B. -/
@[expose] def rigid (ω : ℂ) (B : ZMod n → ℂ) : Prop :=
  ∀ x, torsion x → profile ω x = profile ω B → noSlopes x

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
