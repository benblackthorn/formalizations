module

public import RFT31MinorStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed.Anchor

variable {n : ℕ} [NeZero n]

/-- Each reduction is in the very ring and at the very prime used for the graph. -/
@[expose] def compatible (K : Subfield ℂ) (w : ZMod n → ℂ) : Prop :=
  ∀ (q a m : ℕ), q.Prime → 0 < a → n = q ^ a * m →
    ∀ P : Ideal (integers K), P.IsPrime → (q : integers K) ∈ P →
      ∀ k l : ZMod n, k.val % m = l.val % m →
        ∃ U V : integers K, (U : ℂ) = w k ∧ (V : ℂ) = w l ∧
          Ideal.Quotient.mk P U = Ideal.Quotient.mk P V

/-- Guards at two original frequency labels. -/
@[expose] def anchors (w : ZMod n → ℂ) (p : ℕ) : Prop :=
  ∃ A B : ℕ, w 0 = (A : ℂ) ∧ w (p : ZMod n) = (B : ℂ) ∧
    ¬p ∣ A ∧ ¬p ∣ B ∧ ¬2 ∣ A

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed.Anchor
