module

public import RFT31A31Common

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

open CyclotomicBank

theorem cubic_pair31 {u : ℂ} (hu : IsPrimitiveRoot u 3) :
    ColourPair u (u^2) := by
  have h := hu.pow_eq_one
  constructor
  · rw [← pow_succ']; exact h
  · apply mul_left_cancel₀ (sub_ne_zero.mpr (hu.ne_one (by decide)))
    linear_combination h
  · rfl
  · linear_combination u*h

/-- Exponent 14 at modulus 39 fixes y and interchanges the two
nontrivial cubic characters. It need not fix an unrelated v. -/
theorem flip31 {u y x t : ℂ} (hu : u^3 = 1) (hy : y^13 = 1)
    (move : ∀ z w : ℂ, Path31 z w u (u^2) → Path31 z w (u^2) u →
      Path31 z w y y → Path31 z w x t)
    (hx : x = 0) : t = 0 := by
  refine substitute31 (N:=39) (a:=14) (by decide) (by decide) ?_ hx
  intro z w roots
  have h39 : u^39 = 1 := by
    change u^(3*13) = 1
    rw [pow_mul, hu, one_pow]
  have g39 : y^39 = 1 := by
    change y^(13*3) = 1
    rw [pow_mul, hy, one_pow]
  have h14 : u^14 = u^2 := by
    change u^(3*4+2) = u^2
    rw [pow_add, pow_mul, hu, one_pow, one_mul]
  have g14 : y^14 = y := by rw [pow_succ y 13, hy, one_mul]
  have h := roots u h39
  have g := roots y g39
  rw [h14] at h
  rw [g14] at g
  have e := h.pow 2
  have f : (u^2)^2 = u := by linear_combination u*hu
  rw [f] at e
  exact move z w h e g

/-- A nonzero integer cannot be a purely skew multiple of a
rational thirteenth-root bank. -/
theorem middle_ne31 {u η : ℂ} (hu : u^3 = 1) (he : η^13 = 1)
    {A : ℤ} (hA : A ≠ 0) (m : Bank) :
    (A : ℂ) + (u^2-u)*value η m ≠ 0 := by
  intro h
  have g : (A : ℂ) + (u-u^2)*value η m = 0 := by
    refine flip31 hu he ?_ h
    intro z w f b k
    exact (Path31.int (z:=z) (w:=w) A).add ((b.sub f).mul (k.bank m))
  have e : (A : ℂ) = 0 := by linear_combination (h+g)/2
  exact hA (by exact_mod_cast e)

end RFT31.OriginalSix.Pilot
