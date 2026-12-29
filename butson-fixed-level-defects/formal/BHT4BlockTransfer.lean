module

public import BHT4BlockLift

public section

/- The ambient inverse is an input, not a consequence of
   invertibility on one Fourier block. No surjectivity of J is used. -/
namespace BHT4Block
open BHP3Minor.Lift renaming Raw → Mat

section Transfer

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {J : (Fin 3 → ℂ) → (I → ℂ)}
variable {A B : Matrix I I ℂ} {a b : Mat ℂ}

/-- The map `J` transports the smaller block action to the full matrix action. -/
@[expose] def Intertwines (J : (Fin 3 → ℂ) → (I → ℂ)) (A : Matrix I I ℂ) (a : Mat ℂ) :
    Prop := ∀ x, A.mulVec (J x) = J (a.mulVec x)

omit [DecidableEq I] in
theorem Intertwines.prod (e : Intertwines J A a) (f : Intertwines J B b) :
    Intertwines J (A * B) (a * b) := by
  intro x
  rw [← Matrix.mulVec_mulVec, f x, e _, Matrix.mulVec_mulVec]

theorem Intertwines.power (e : Intertwines J A a) (n : ℕ) :
    Intertwines J (A^n) (a^n) := by
  induction n with
  | zero =>
    intro x
    rw [pow_zero, pow_zero, Matrix.one_mulVec, Matrix.one_mulVec]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.prod e

theorem Intertwines.inverse (e : Intertwines J B b)
    (ambient : B⁻¹ * B = 1) (small : b * b⁻¹ = 1) :
    Intertwines J B⁻¹ b⁻¹ := by
  intro x
  calc
    _ = (B⁻¹).mulVec (J ((b * b⁻¹).mulVec x)) := by rw [small, Matrix.one_mulVec]
    _ = (B⁻¹).mulVec (B.mulVec (J ((b⁻¹).mulVec x))) := by rw [← Matrix.mulVec_mulVec, e _]
    _ = _ := by rw [Matrix.mulVec_mulVec, ambient, Matrix.one_mulVec]

theorem transfer (inj : Function.Injective J)
    (e : Intertwines J A a) (f : Intertwines J B b)
    (ambient : B⁻¹ * B = 1)
    (small_ne : a^10 * (b*a^10*b⁻¹) ≠ (b*a^10*b⁻¹) * a^10) :
    A^10 * (B*A^10*B⁻¹) ≠ (B*A^10*B⁻¹) * A^10 := by
  have right : b * b⁻¹ = 1 := by
    rcases Matrix.nonsing_inv_cancel_or_zero b with h|h
    · exact h.2
    · exact False.elim (small_ne (by simp only [h, mul_zero, zero_mul]))
  have p := e.power 10
  have q := (f.prod p).prod (f.inverse ambient right)
  intro comm
  apply small_ne
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  apply inj
  rw [← (p.prod q) x, ← (q.prod p) x, comm]

theorem transfer_generic (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5)
    (inj : Function.Injective J)
    (e : Intertwines J A (normalized (1/2) ζ))
    (f : Intertwines J B (normalized (1/2) (ζ^3)))
    (unitB : IsUnit B.det) :
    A^10 * (B*A^10*B⁻¹) ≠ (B*A^10*B⁻¹) * A^10 :=
  transfer inj e f (Matrix.nonsing_inv_mul B unitB) (complex_not_commuting ζ hζ)

end Transfer

end BHT4Block
