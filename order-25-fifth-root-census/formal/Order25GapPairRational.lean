module

public import Order25GapPairVandermonde
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Order25GapPairPhysical
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Algebra.Field.ZMod

public section

/- At any primitive fifth root ζ, the powers 1, ζ, ζ² and ζ³ are linearly independent over ℚ.
-/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair

open Polynomial
open LegendrePairs.Order25.Lines (tone tone_add tone_zero tone_fifth tone_inj)

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

theorem clock_power (u : F) (n : ℕ) : tone u ^ n = tone ((n:F)*u) := by
  induction n with
  | zero => rw [pow_zero,Nat.cast_zero,zero_mul,tone_zero]
  | succ n ih => rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,tone_add]

theorem clock_primitive (u : F) (hu : u ≠ 0) : IsPrimitiveRoot (tone u) 5 := by
  constructor
  · rw [tone_fifth]
  · intro n hn
    have hx : (n:F)*u = 0 := tone_inj ((clock_power u n).symm.trans (hn.trans tone_zero.symm))
    have hz : (n:F) = 0 := mul_right_cancel₀ hu (hx.trans (zero_mul u).symm)
    have e : tone (1:F) = root := by
      change root ^ (1:F).val = root
      rw [show (1:F).val = 1 by decide,pow_one]
    apply primitive.dvd_of_pow_eq_one
    change root ^ n = 1
    rw [← e,clock_power,hz,zero_mul,tone_zero]

/-- The rational polynomial of degree at most three with the four given coefficients. -/
def ticketPoly (v : Ticket ℚ) : Polynomial ℚ :=
  C v.1 + X * C v.2.1 + X^2 * C v.2.2.1 + X^3 * C v.2.2.2

theorem ticket_eval (u : F) (v : Ticket ℚ) :
    aeval (tone u) (ticketPoly v) = evaluate (Rat.castHom ℂ) u v := by
  have e₂ : tone u ^ 2 = tone (u*2) := by
    rw [pow_two,← tone_add]
    exact congrArg tone (by ring)
  have e₃ : tone u ^ 3 = tone (u*3) := by
    rw [show (3:ℕ)=2+1 by decide,pow_succ,e₂,← tone_add]
    exact congrArg tone (by ring)
  simp only [ticketPoly,evaluate,map_add,map_mul,map_pow,aeval_X,aeval_C,e₂,e₃]; rfl

theorem ticket_divides (u : F) (hu : u ≠ 0) (v : Ticket ℚ) :
    evaluate (Rat.castHom ℂ) u v = 0 ↔ cyclotomic 5 ℚ ∣ ticketPoly v := by
  rw [← ticket_eval,← minpoly.dvd_iff,
    ← cyclotomic_eq_minpoly_rat (clock_primitive u hu) (by decide)]

theorem rational_four (u : F) (hu : u ≠ 0) (v : Ticket ℚ) :
    evaluate (Rat.castHom ℂ) u v = 0 ↔ v = (0,0,0,0) := by
  constructor
  · intro h
    apply (vanishing_four (Rat.castHom ℂ) v).mp
    intro t ht
    exact (ticket_divides t ht v).mpr ((ticket_divides u hu v).mp h)
  · intro h
    exact (vanishing_four (Rat.castHom ℂ) v).mpr h u hu

theorem rational_rows (b : Bool) (u : F) (hu : u ≠ 0)
    (Y : Matrix Axis Axis ℚ) :
    Y ∈ eqs (Rat.castHom ℂ) (board b u) ↔ balanced b Y := by
  rw [ticket_iff (Rat.castHom ℂ) b u hu Y]
  constructor
  · exact fun h i l => (rational_four u hu _).mp (h i l)
  · exact fun h i l => (rational_four u hu _).mpr (h i l)

theorem extend_balanced {K : Type} [Field K] (σ : K →+* ℂ)
    (b : Bool) (Y : Matrix Axis Axis K) :
    balanced b (extend σ Y) ↔ balanced b Y := by
  rw [← all_units b (RingHom.id ℂ) (extend σ Y),← all_units b σ Y]; rfl

theorem rational_modes (b : Bool) (Y : Matrix Axis Axis ℚ) :
    Y ∈ eqs (Rat.castHom ℂ) (board b 1) ↔
      ∀ u : F, u ≠ 0 →
        packed b u (pack (extend (Rat.castHom ℂ) Y)) = pack (extend (Rat.castHom ℂ) Y) :=
  (rational_rows b 1 one_ne_zero Y).trans (all_modes b (Rat.castHom ℂ) Y)

end LegendrePairs.Order25.FifthCensus.GapPair
end
