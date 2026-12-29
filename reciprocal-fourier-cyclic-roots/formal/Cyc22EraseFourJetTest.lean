module

public import Cyc22EraseFourReadExp
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Recover Short Schur
open Sound (F wave wave_add)
open Polynomial

/-- Vanishing of all four jet coefficients. -/
@[expose] def void (y : Digit F) : Prop := y.k₀ = 0 ∧ y.k₁ = 0 ∧ y.k₂ = 0 ∧ y.k₃ = 0

theorem drop (R S : P) (i : ℕ) (lt : i < 4) :
    (Int.castRingHom F) ((11 * R + X^4*S).coeff i) = 0 := by
  have cast : (11:P) = C (11:ℤ) := by simp
  rw [cast,coeff_add,coeff_C_mul,coeff_X_pow_mul',ite_eq_right (not_le.mpr lt),add_zero,
    map_mul,show Int.castRingHom F (11:ℤ) = 0 by decide,zero_mul]

theorem erased {x : Digit ℤ} {A : P} (h : weak A) (r : shows A x) :
    void (transport (Int.castRingHom F) x) := by
  obtain ⟨R,S,h⟩ := h
  obtain ⟨k,g⟩ := r
  have e : poly x = 11 * R + X^4*(S-k) := by
    calc
      poly x = (poly x + X^4*k) - X^4*k := by ring
      _ = _ := by rw [← g,h]; ring
  have digit (i : ℕ) (lt : i < 4) :
      Int.castRingHom F ((poly x).coeff i) = 0 := by rw [e]; exact drop _ _ i lt
  simp only [poly, coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow] at digit
  unfold void transport
  refine ⟨?_,?_,?_,?_⟩
  · simpa using digit 0 (by decide)
  · simpa using digit 1 (by decide)
  · simpa using digit 2 (by decide)
  · simpa using digit 3 (by decide)

/-- Necessary is one-way. No extra parameter or modular-zero converse. -/
theorem necessary {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {w : MapKey} {M : Finset Key} {p : LayerPair} {c a b d v j l r s t u : Key}
    (board : Board q w M p c a b d v j l) (selection : Slice M r s t u) :
    void (deckDigits F v j l a b d c r s t u) := by
  rw [← transport_deck (Int.castRingHom F)]
  exact erased (sub_lost (ordered hq board selection)) (show_deck _ _ _ _ _ _ _ _ _ _ _)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
end
