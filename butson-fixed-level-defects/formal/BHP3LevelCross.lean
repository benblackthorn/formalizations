module

public import BHC5CurveRows
public import Mathlib.RingTheory.RootsOfUnity.Complex

public section

/- A level is attainable by arbitrary row and column *phases*.
The cross-product identity itself needs no division, nor any
assumption that the phase multipliers are fifth roots. -/
namespace BHP3Rect.Level
open scoped ComplexConjugate

variable {I : Type} (H : Matrix I I ℂ)

/-- Positive levels reachable by row and column phases. -/
@[expose] def attainable : Set ℕ :=
  Butson.SheetMeasure.CurveRows.attainable H

theorem obstruction {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 5) (a i b j : I)
    (h : H i j * H a b = ζ * (H i b * H a j)) (r c : I → ℂ)
    (k : ℕ) (e : ∀ p q, (r p * H p q * c q)^k = 1) : 5 ∣ k := by
  have g : (r i * H i j * c j) * (r a * H a b * c b) =
      ζ * ((r i * H i b * c b) * (r a * H a j * c j)) := by
    linear_combination (r i * r a * c b * c j) * h
  have q := congrArg (fun z : ℂ => z^k) g
  change ((r i * H i j * c j) * (r a * H a b * c b))^k =
      (ζ * ((r i * H i b * c b) * (r a * H a j * c j)))^k at q
  rw [mul_pow (r i * H i j * c j),mul_pow ζ,mul_pow (r i * H i b * c b),
    e i j,e a b,e i b,e a j] at q
  simp only [mul_one] at q
  exact hζ.dvd_of_pow_eq_one k q.symm

theorem least_five {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 5) (a i b j : I)
    (h : H i j * H a b = ζ * (H i b * H a j)) (hf : ∀ p q, H p q ^ 5 = 1) :
    IsLeast (attainable H) 5 := by
  constructor
  · refine ⟨by decide, fun _ => 1, fun _ => 1, ?_, ?_, ?_⟩
    · intro p
      rw [map_one,one_mul]
    · intro p
      rw [map_one,one_mul]
    · intro p q
      rw [one_mul,mul_one,hf]
  · rintro k ⟨hk,r,c,_,_,e⟩
    exact Nat.le_of_dvd hk (obstruction H hζ a i b j h r c k e)

end BHP3Rect.Level
