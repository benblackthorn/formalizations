module

public import RFT21NegativePair
public import Mathlib.Data.Fintype.BigOperators

public section

/- Carry the original two linear arrays into a commutative complex
   algebra. The dual coefficient on a time mark is −N, not −1. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
open BoundaryFibre
open scoped Classical

variable (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- Labels for group coordinates and Fourier modes. -/
abbrev Label := G ⊕ AddChar G ℂ

/-- A transform row evaluated in the coefficient algebra. -/
@[expose] def mode (M : AddChar G ℂ → G → ℂ) (x : G → R) (χ : AddChar G ℂ) : R :=
  ∑ g : G, algebraMap ℂ R (M χ g) * x g

/-- Original coordinates together with their forward Fourier modes. -/
@[expose] def forms (x : G → R) : Label G → R := Sum.elim x (mode G (forward G) x)

/-- Negatively scaled reciprocal coordinates and their backward Fourier modes. -/
@[expose] def against (y : G → R) : Label G → R :=
  Sum.elim (fun g => algebraMap ℂ R (-(Fintype.card G : ℂ)) * y g) (mode G (backward G) y)

/-- Prescribed products on coordinate and character labels. -/
@[expose] def charges (r : ℝ) : Label G → ℂ :=
  Sum.elim (fun _ => -(Fintype.card G : ℂ)) (negativePowers G r)

theorem dual_over (p : G → ℂ) (y : G → R) :
    (∑ χ : AddChar G ℂ, algebraMap ℂ R (read (forward G) p χ) * mode G (backward G) y χ) =
      algebraMap ℂ R (Fintype.card G : ℂ) * ∑ g : G, algebraMap ℂ R (p g) * y g := by
  let c := algebraMap ℂ R
  calc
    _ = ∑ χ : AddChar G ℂ, ∑ g : G,
        c (read (forward G) p χ * backward G χ g) * y g := by
      apply Finset.sum_congr rfl
      intro χ _
      rw [mode,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      rw [map_mul,mul_assoc]
    _ = ∑ g : G, c (∑ χ : AddChar G ℂ, read (forward G) p χ * backward G χ g) * y g := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro g _
      rw [map_sum,Finset.sum_mul]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      rw [column G p g,map_mul,mul_assoc]

theorem annihilates (p : G → ℂ) (y : G → R) :
    (∑ l : Label G, algebraMap ℂ R (forms G p l) * against G y l) = 0 := by
  rw [Fintype.sum_sum_type]
  change (∑ g : G, algebraMap ℂ R (p g) *
      (algebraMap ℂ R (-(Fintype.card G : ℂ)) * y g)) +
    (∑ χ : AddChar G ℂ, algebraMap ℂ R (read (forward G) p χ) * mode G (backward G) y χ) = 0
  rw [dual_over G p y,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro g _
  rw [map_neg]
  ring

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
