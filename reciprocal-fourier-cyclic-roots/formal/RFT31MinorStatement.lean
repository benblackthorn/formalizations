module

public import RFT31IncidenceStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed

variable {n : ℕ} [NeZero n]

/-- Individual reciprocal equations on labelled torsion points. -/
@[expose] def equalFibre (ω : ℂ) (v : ZMod n → ℂ) : Set (ZMod n → ℂ) :=
  {x | x 0 = 1 ∧ torsion x ∧ profile ω x = profile ω v}

/-- Original mate equations, with the first time label normalized. -/
@[expose] def mateFibre (v : ZMod n → ℂ) : Set (ZMod n → ℂ) :=
  {x | x 0 = 1 ∧ torsion x ∧ mating v x}

/-- The order is in the pointwise monoid of the entire row. The maximum
is a bound, not a claimed multiple of every order. -/
@[expose] def controlled (S : Set (ZMod n → ℂ)) (d C : ℕ) : Prop :=
  S.Finite ∧ ∀ x ∈ S, certificate x d C ∧ 0 < orderOf x ∧
    orderOf x ≤ multiplier n d C * 2 ^ (n - 1)

/-- The graph hypotheses are separate, even on the same fixed row. -/
@[expose] def effective : Prop :=
  ∀ (m : ℕ) [NeZero m] (ω : ℂ) (K : Subfield ℂ) (v : ZMod m → ℂ) (C : ℕ),
    IsPrimitiveRoot ω m → ω ∈ K → fixedOrder v C → (∀ k, profile ω v k ∈ K) →
    (connected K (profile ω v) → controlled (equalFibre ω v) 0 C) ∧
    (connected K (opposite ω v) → controlled (mateFibre v) 1 C)

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed
