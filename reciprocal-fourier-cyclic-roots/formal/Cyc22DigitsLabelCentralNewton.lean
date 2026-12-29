module

public import Cyc22DigitsLabelCentralNormalize
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Digits.Center

open C22Incidence
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Fourth power sum from the first four elementary symmetric coefficients. -/
@[expose] def fourth (a b c d : F) : F := a^4 - 6*a^2*b + 3*b^2 + 8*a*c - 6*d

/-- 24 times the elementary fourth polynomial on three labels.
No injectivity of the scalar coordinates is needed here. -/
theorem triple (S : Keys) (t : F → F) (hs : S.card = 3) :
    fourth (∑ x ∈ S, t x ^ 1) (∑ x ∈ S, t x ^ 2)
      (∑ x ∈ S, t x ^ 3) (∑ x ∈ S, t x ^ 4) = 0 := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp hs
  simp [fourth,hab,hac,hbc]
  ring

/-- The unknown constant coefficient of the quintic is eliminated
by comparing two of its true roots. -/
@[expose] def quint (m x : F) : F :=
  24*x^5 - 24*m*x^4 + 12*m*(m-1)*x^3 - 4*m*(m-1)*(m-2)*x^2 +
    m*(m-1)*(m-2)*(m-3)*x

theorem quint_difference (m a b : F) :
    quint m a - quint m b = (a-b) * fourth
      (m-a^1-b^1) (m-a^2-b^2) (m-a^3-b^3) (m-a^4-b^4) := by
  unfold quint fourth
  ring

theorem quint_const {D : Keys} {t : F → F} {m : F} (hc : D.card = 5)
    (h : Four D t m) {x y : F} (hx : x ∈ D) (hy : y ∈ D) :
    quint m (t x) = quint m (t y) := by
  by_cases e : x = y
  · rw [e]
  let S := (D.erase x).erase y
  have hy' : y ∈ D.erase x := Finset.mem_erase.mpr ⟨Ne.symm e,hy⟩
  have hs : S.card = 3 := by
    rw [show S = (D.erase x).erase y from rfl,Finset.card_erase_of_mem hy',
      Finset.card_erase_of_mem hx,hc]
  have ht (j : ℕ) (hj : j ≤ 3) :
      (∑ z ∈ S, (t z)^(j+1)) = m - (t x)^(j+1) - (t y)^(j+1) := by
    have he := h j hj
    rw [← Finset.add_sum_erase _ _ hx,← Finset.add_sum_erase _ _ hy'] at he
    rw [← he]
    unfold S
    ring
  have hz := triple S t hs
  rw [ht 0 (by decide),ht 1 (by decide),ht 2 (by decide),ht 3 (by decide)] at hz
  rw [← sub_eq_zero,quint_difference,hz,mul_zero]

end C22Digits.Center

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
