module

public import BHP3LevelCross
public import BHP3LevelEntries

public section

/- The witness uses the northwest 2-by-2 and keeps both second
indices constant. Neither basis relabelling nor conjugation is used. -/
namespace BHP3Rect.Level
open Square Rows Stack Paired Gauss
open Spectrum.Listed (anchor)

variable (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5)

/-- Order-ten matrix obtained by applying the primitive character to the seed exponents. -/
@[expose] noncomputable def seed := entries (phase ζ hζ) Transport.cell

/-- Matrix of fifth roots obtained from the ordinary tensor-square exponents. -/
@[expose] noncomputable def square := entries (phase ζ hζ) ordinary

theorem square_read (i j : Site) :
    square ζ hζ i j = seed ζ hζ i.1 j.1 * seed ζ hζ i.2 j.2 :=
  (phase ζ hζ).add _ _

theorem seed_col (i : Axis) : Transport.cell i Stack.origin = 0 := by
  rcases i with ⟨b,s⟩
  cases b <;> simp [Transport.cell,Stack.origin,anchor,E]

theorem square_col (i : Site) : ordinary i (Stack.origin,Stack.origin) = 0 := by
  simp only [ordinary,seed_col,add_zero]

/-- Next index after the anchor in the first five-element block. -/
def second : Axis := (false,1)

theorem seed_cross :
    seed ζ hζ second second * seed ζ hζ Stack.origin Stack.origin =
      ζ * (seed ζ hζ second Stack.origin * seed ζ hζ Stack.origin second) := by
  have hp : (phase ζ hζ).val 1 = ζ := Integral.powers_one ζ hζ.pow_eq_one
  simp only [seed,entries,Matrix.of_apply,Transport.cell,second,Stack.origin,anchor,E,
    one_mul,zero_mul,(phase ζ hζ).zero,hp,mul_one]

theorem square_cross (r c : Axis) :
    square ζ hζ (second,r) (second,c) * square ζ hζ (Stack.origin,r) (Stack.origin,c) =
      ζ * (square ζ hζ (second,r) (Stack.origin,c) * square ζ hζ (Stack.origin,r) (second,c)) := by
  simp only [square_read]
  linear_combination (seed ζ hζ r c)^2 * seed_cross ζ hζ

theorem seed_result : BH5 (seed ζ hζ) ∧ IsLeast (attainable (seed ζ hζ)) 5 := by
  have h := hadamard (seed_balance ζ hζ (by decide)) Stack.origin seed_col
  exact ⟨h,least_five _ hζ _ _ _ _ (seed_cross ζ hζ) h.2.2⟩

theorem square_result :
    Fintype.card Site = 100 ∧ BH5 (square ζ hζ) ∧ IsLeast (attainable (square ζ hζ)) 5 := by
  have h := hadamard (square_balance ζ hζ (by decide)) (Stack.origin,Stack.origin) square_col
  exact ⟨by decide,h,least_five _ hζ _ _ _ _ (square_cross ζ hζ Stack.origin Stack.origin) h.2.2⟩

end BHP3Rect.Level
