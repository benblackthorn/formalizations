module

public import Cyc22PaleyBandSixUpperLaw

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Upper

open IntegralJet

namespace Reduce

/-- Scale factor for degree n relative to level j plus three. -/
abbrev dilation (l : F) (j n : ℕ) := l^n / l^(j+3)
/-- Tape rescaled by the degree-dependent dilation. -/
abbrev stretch (l : F) (f : Tape) : Tape := fun j n => dilation l j n * f j n

variable {l m a b c : F} {f g : Tape}

theorem shift_ratio (hl : l ≠ 0) {j n d : ℕ} (hd : d ≤ n) (he : d ≤ j) :
    dilation l (j-d) (n-d) = dilation l j n := by
  apply (div_eq_div_iff (pow_ne_zero _ hl) (pow_ne_zero _ hl)).mpr
  rw [← pow_add,← pow_add,show n-d+(j+3) = n+(j-d+3) by omega]

theorem back_scale (hl : l ≠ 0) (f : Tape) (j n d : ℕ) (h : d ≤ n) :
    back (stretch l f) j n d = dilation l j n * back f j n d := by
  by_cases he : d ≤ j
  · simp only [back,ite_eq_left he,stretch,shift_ratio hl h he,mul_left_comm]
  · simp only [back,ite_eq_right he,mul_zero]

theorem stretch_four (hl : l ≠ 0) (h : FourRule f m a b c) :
    FourRule (stretch l f) m a b c := by
  constructor
  · intro j hj
    rw [stretch,h.first j hj]
    split
    · subst j
      exact (mul_one _).trans (div_self (pow_ne_zero 3 hl))
    · exact mul_zero _
  · intro j n hn
    rw [stretch,h.far j n hn,mul_zero]
  · intro j hj n hn h₁
    rw [stretch,mul_left_comm,h.step j hj n hn h₁,back_scale hl f j n 1 (by omega),
      back_scale hl f j n 2 (by omega),back_scale hl f j n 3 (by omega),
      back_scale hl f j n 4 (by omega)]
    ring

theorem stretch_two (hl : l ≠ 0) (h : TwoRule g) : TwoRule (stretch l g) := by
  constructor
  · intro j n hn
    rw [stretch,h.far j n hn,mul_zero]
  · intro j hj n hn h₁
    rw [stretch,mul_left_comm,h.step j hj n hn h₁,back_scale hl g j n 2 hn]

end Reduce

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
