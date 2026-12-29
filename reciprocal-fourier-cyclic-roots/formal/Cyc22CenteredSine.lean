module

public import Cyc22SquarePrimeCut

/-! The exact two missing frequencies for the centered ordered seed. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter
namespace Seed

/-- Antisymmetric part of the wave without division by two. -/
@[expose] noncomputable def sine (w : F → ℂ) (a : F) : ℂ := w a - w (-a)

/-- Symmetric sum of the wave at opposite positions. -/
@[expose] noncomputable def cosine (w : F → ℂ) (a : F) : ℂ := w a + w (-a)

/-- Symmetric wave sum with the constant two subtracted. -/
@[expose] noncomputable def weight (w : F → ℂ) (a : F) : ℂ := cosine w a - 2

/-- Four signed singletons: 2, 5, −3, −4 in the plus channel. -/
@[expose] noncomputable def tone (w : F → ℂ) (x : F) : ℂ :=
  weight w 2 * sine w (x * 2) + weight w 5 * sine w (x * 5) -
  weight w 3 * sine w (x * 3) - weight w 4 * sine w (x * 4)

theorem sine_neg (w : F → ℂ) (x : F) : sine w (-x) = -sine w x := by
  simp only [sine, neg_neg, neg_sub]

theorem weight_neg (w : F → ℂ) (x : F) : weight w (-x) = weight w x := by
  unfold weight cosine
  rw [neg_neg, add_comm (w (-x)) (w x)]

theorem tone_neg (w : F → ℂ) (x : F) : tone w (-x) = -tone w x := by
  simp only [tone, neg_mul, sine_neg]
  ring

private theorem cosine_neg (w : F → ℂ) (x : F) : cosine w (-x) = cosine w x := by
  unfold cosine
  rw [neg_neg, add_comm (w (-x)) (w x)]

private theorem sine_mul (w : F → ℂ) (hw : ∀ a b, w (a + b) = w a * w b) (x y : F) :
    sine w x * sine w y = cosine w (x + y) - cosine w (x - y) := by
  simp only [sine, cosine, sub_eq_add_neg, neg_add_rev, neg_neg, hw]
  ring

private theorem translate (w : F → ℂ) (hw : ∀ a b, w (a + b) = w a * w b) (x y : F) :
    weight w y * sine w (x * y) =
      sine w ((x + 1) * y) + sine w ((x - 1) * y) - 2 * sine w (x * y) := by
  simp only [weight, sine, cosine, sub_eq_add_neg, add_mul, neg_mul, one_mul,
    neg_add_rev, neg_neg, hw]
  ring

private noncomputable def rawTone (w : F → ℂ) (x : F) : ℂ :=
  sine w (x * 2) + sine w (x * 5) - sine w (x * 3) - sine w (x * 4)

private theorem expand (w : F → ℂ) (hw : ∀ a b, w (a + b) = w a * w b) (x : F) :
    tone w x = rawTone w (x + 1) + rawTone w (x - 1) - 2 * rawTone w x := by
  simp only [tone, translate w hw, rawTone]
  ring

private theorem raw_one (w : F → ℂ) :
    rawTone w 1 = sine w 2 + sine w 5 - sine w 3 - sine w 4 := by
  simp only [rawTone, one_mul]

private theorem raw_two (w : F → ℂ) :
    rawTone w 2 = sine w 4 - sine w 1 + sine w 5 + sine w 3 := by
  rw [rawTone, show (2 : F) * 2 = 4 by decide, show (2 : F) * 5 = -1 by decide,
      show (2 : F) * 3 = -5 by decide, show (2 : F) * 4 = -3 by decide]
  simp only [sine_neg]
  ring

private theorem raw_three (w : F → ℂ) :
    rawTone w 3 = -sine w 5 + sine w 4 + sine w 2 - sine w 1 := by
  rw [rawTone, show (3 : F) * 2 = -5 by decide, show (3 : F) * 5 = 4 by decide,
      show (3 : F) * 3 = -2 by decide, show (3 : F) * 4 = 1 by decide]
  simp only [sine_neg]
  ring

private theorem raw_four (w : F → ℂ) :
    rawTone w 4 = -sine w 3 - sine w 2 - sine w 1 - sine w 5 := by
  rw [rawTone, show (4 : F) * 2 = -3 by decide, show (4 : F) * 5 = -2 by decide,
      show (4 : F) * 3 = 1 by decide, show (4 : F) * 4 = 5 by decide]
  simp only [sine_neg]
  ring

theorem tone_two (w : F → ℂ) (hw : ∀ a b, w (a + b) = w a * w b) :
    tone w 2 =
      sine w 1 + 2 * sine w 2 - 3 * sine w 3 - 2 * sine w 4 - 2 * sine w 5 := by
  rw [expand w hw, show (2 : F) + 1 = 3 by decide, show (2 : F) - 1 = 1 by decide,
    raw_one, raw_two, raw_three]
  ring

theorem tone_three (w : F → ℂ) (hw : ∀ a b, w (a + b) = w a * w b) :
    tone w 3 = -3 * sine w 2 - sine w 4 + 2 * sine w 5 := by
  rw [expand w hw, show (3 : F) + 1 = 4 by decide, show (3 : F) - 1 = 2 by decide,
    raw_two, raw_three, raw_four]
  ring

/-- The two excluded inverse coefficients have the same cross numerator. -/
theorem cross (w : F → ℂ) (hw : ∀ a b, w (a + b) = w a * w b) :
    sine w 3 * tone w 2 = sine w 2 * tone w 3 := by
  rw [tone_two w hw, tone_three w hw]
  calc
    _ = sine w 3 * sine w 1 + 2 * (sine w 3 * sine w 2) -
        3 * (sine w 3 * sine w 3) - 2 * (sine w 3 * sine w 4) -
        2 * (sine w 3 * sine w 5) := by ring
    _ = -3 * (sine w 2 * sine w 2) - sine w 2 * sine w 4 +
        2 * (sine w 2 * sine w 5) := by
      simp only [sine_mul w hw]
      change cosine w 4 - cosine w 2 + 2 * (cosine w 5 - cosine w 1) -
        3 * (cosine w (-5) - cosine w 0) - 2 * (cosine w (-4) - cosine w (-1)) -
        2 * (cosine w (-3) - cosine w (-2)) =
          -3 * (cosine w 4 - cosine w 0) - (cosine w (-5) - cosine w (-2)) +
            2 * (cosine w (-4) - cosine w (-3))
      simp only [cosine_neg]
      ring
    _ = _ := by ring

end Seed
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter
