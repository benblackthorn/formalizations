module

public import Mathlib.RingTheory.RootsOfUnity.Complex

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.ShortRelation

open scoped Classical

variable {ι : Type}

/-- The finite support indexes occurrences. Repetitions and zero coefficients are allowed. -/
noncomputable abbrev weighted (s : Finset ι) (a : ι → ℤ) (z : ι → ℂ) : ℂ :=
  ∑ i ∈ s, (a i : ℂ) * z i

/-- Terms having a specified common power. -/
noncomputable abbrev piece (s : Finset ι) (z : ι → ℂ) (M : ℕ) (t : ℂ) :=
  s.filter fun i => z i ^ M = t

/-- Each set of terms with the same power cancels separately. -/
@[expose] def grouped (s : Finset ι) (a : ι → ℤ) (z : ι → ℂ) (M : ℕ) : Prop :=
  ∀ t : ℂ, weighted (piece s z M t) a z = 0

/-- A common multiple of the primes through the number of occurrences. -/
@[expose] def captures (s : Finset ι) (M : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ s.card → p ∣ M

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.ShortRelation
