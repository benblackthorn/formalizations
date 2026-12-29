module

public import Cyc22Shared93Wave

public section

open scoped BigOperators

namespace Cyc22.Shared93.Dual

open Jet
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact
variable {q : ℂ} {J : Type}

/-- Degree below ten with enough input and sampled keys for moment recovery. -/
@[expose] def window (X : Finset Key) (r : ℕ) (k : J → Key) : Prop :=
  r < X.card ∧ r < 10 ∧
    ∃ H : Finset Key, r < H.card ∧ ∀ t ∈ H, ∃ j, k j = t

end Cyc22.Shared93.Dual
