module

public import Cyc22Shared93Claim

public section

open scoped BigOperators

namespace Cyc22.Shared93.Change

variable {I J F : Type} [Field F]

/-- Weighted combination of the selected rows evaluated at one column. -/
@[expose] def mix (s : Finset I) (A : I → J → F) (v : I → F) (j : J) : F :=
  ∑ i ∈ s, v i * A i j

/-- Linear independence condition on the chosen rows. -/
@[expose] def free (s : Finset I) (A : I → J → F) : Prop :=
  ∀ v, (∀ j, mix s A v j = 0) → ∀ i ∈ s, v i = 0

theorem mix_eq_sum (s : Finset I) (A : I → J → F) (v : I → F) (j : J) :
    mix s A v j = ∑ i ∈ s, v i * A i j := rfl

theorem free_iff (s : Finset I) (A : I → J → F) :
    free s A ↔ ∀ v, (∀ j, mix s A v j = 0) → ∀ i ∈ s, v i = 0 := Iff.rfl

/-- Representation of a specified row by the chosen rows. -/
@[expose] def generated (s : Finset I) (p : I) (A : I → J → F) : Prop :=
  ∃ v, ∀ j, A p j = mix s A v j

/-- No specialization of arbitrary complex coefficients is presumed. -/
structure Descent where
  /-- Relation between complex entries and their residue specializations. -/
  spec : ℂ → Key → Prop
  sub : ∀ {a b : ℂ} {x y : Key}, spec a x → spec b y → spec (a-b) (x-y)
  mul : ∀ {a b : ℂ} {x y : Key}, spec a x → spec b y → spec (a*b) (x*y)
  zero : ∀ {a : ℂ} {x : Key}, spec a x → a = 0 → x = 0

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

end Cyc22.Shared93.Change
