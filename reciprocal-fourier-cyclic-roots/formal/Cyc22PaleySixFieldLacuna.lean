module

public import Cyc22PaleySixFieldCut
public import Cyc22PaleySixFieldVieta

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

/-- The even row is at 0,4,5; the odd row at 1,2,6. -/
structure Lacuna where
  /-- Coefficient of degree 0 in the polynomial with its cubic term omitted. -/
  a : ℂ
  /-- Coefficient of degree 1 in the polynomial with its cubic term omitted. -/
  b : ℂ
  /-- Coefficient of degree 2 in the polynomial with its cubic term omitted. -/
  c : ℂ
  /-- Coefficient of degree 4 in the polynomial with its cubic term omitted. -/
  d : ℂ
  /-- Coefficient of degree 5 in the polynomial with its cubic term omitted. -/
  e : ℂ
  /-- Coefficient of degree 6 in the polynomial with its cubic term omitted. -/
  f : ℂ

namespace Lacuna

variable (L : Lacuna)

/-- Evaluation of the six-term polynomial missing the cubic monomial. -/
@[expose] def value (z : ℂ) : ℂ :=
  L.a+L.b*z+L.c*z^2+L.d*z^4+L.e*z^5+L.f*z^6

/-- Coefficient sum with negative terms at degrees one, two and six. -/
@[expose] def sign : ℂ := L.a-L.b-L.c+L.d+L.e-L.f

/-- The six coefficients are not all zero. -/
@[expose] def live : Prop :=
  ¬(L.a = 0 ∧ L.b = 0 ∧ L.c = 0 ∧ L.d = 0 ∧ L.e = 0 ∧ L.f = 0)

/-- Vanishing of the polynomial on the waves of all chosen sites. -/
@[expose] def clears (q : C22ProjectiveRoot) (W : Keys) : Prop :=
  ∀ x ∈ W, L.value (capWave q x) = 0

theorem top {q : C22ProjectiveRoot} {W : Keys} (hc : W.card = 5)
    (hl : L.live) (hz : L.clears q W) : L.f ≠ 0 := by
  intro h
  have hx := cut_five (q := q) hc 5 (.inr rfl) L.a L.b L.c L.e L.d
    (fun u hu => by
      have he := hz u hu
      rw [value,h] at he
      linear_combination he)
  exact hl ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.2,hx.2.2.2.1,h⟩

/-- Fifth-degree coefficient adjusted by the leading term and the first wave sum. -/
@[expose] def beta (q : C22ProjectiveRoot) (r : Five) : ℂ :=
  L.e + L.f*r.sym1 (capWave q)

end Lacuna

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
