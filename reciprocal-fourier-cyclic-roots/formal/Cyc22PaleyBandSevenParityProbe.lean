module

public import Cyc22PaleyBandSevenParitySet

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Parity

variable {K : Type*} [Field K] [CharP K 2]

/-- Wave cell at a frequency multiplied by its argument. -/
@[expose] def tone (w : Wave K) (k x : F) : K := w.cell (k*x)

/-- Unit point mass at the specified field site. -/
@[expose] def deltaAt (K : Type*) [Field K] (z x : F) : K :=
  if x = z then 1 else 0

/-- Sum of the function values at the four panel entries. -/
@[expose] def first (g : F → K) (p : Panel) : K :=
  g p.a + g p.b + g p.c + g p.d

/-- Sum of the function over the six pairwise panel sums. -/
@[expose] def second (g : F → K) (p : Panel) : K :=
  g (p.a+p.b) + g (p.a+p.c) + g (p.a+p.d) +
    g (p.b+p.c) + g (p.b+p.d) + g (p.c+p.d)

/-- First panel sum with every argument doubled. -/
@[expose] def twins (g : F → K) (p : Panel) : K := first (fun x => g (2*x)) p

theorem first_pair (w : Wave K) (k : F) (p : Panel) :
    first (tone w k) p ^ 2 = twins (tone w k) p := by
  have h : ∀ x, tone w k (2*x) = tone w k x ^ 2 := by
    intro x
    rw [tone,mul_left_comm,wave_double,tone]
  have h₂ : ∀ x y : K, (x+y)^2 = x^2+y^2 := by
    intro x y
    rw [add_sq,binary_two,zero_mul,zero_mul,add_zero]
  simp only [twins,first,h,h₂]

omit [CharP K 2] in
theorem second_eval (w : Wave K) (k : F) (p : Panel) :
    second (tone w k) p =
    tone w k p.a * tone w k p.b + tone w k p.a * tone w k p.c +
    tone w k p.a * tone w k p.d + tone w k p.b * tone w k p.c +
    tone w k p.b * tone w k p.d + tone w k p.c * tone w k p.d := by
  simp only [second,tone,mul_add,w.add]

theorem first_probe (w : Wave K) (z : F) (p : Panel) :
    (∑ k, first (tone w k) p * w.cell (k * -z)) = first (deltaAt K z) p := by
  simp only [first,tone,add_mul,Finset.sum_add_distrib,probe_wave,deltaAt]

theorem second_probe (w : Wave K) (z : F) (p : Panel) :
    (∑ k, second (tone w k) p * w.cell (k * -z)) = second (deltaAt K z) p := by
  simp only [second,tone,add_mul,Finset.sum_add_distrib,probe_wave,deltaAt]

theorem twins_probe (w : Wave K) (z : F) (p : Panel) :
    (∑ k, twins (tone w k) p * w.cell (k * -z)) = twins (deltaAt K z) p := by
  simp only [twins,first,tone,add_mul,Finset.sum_add_distrib,probe_wave,deltaAt]

theorem first_zero (w : Wave K) (p : Panel) : first (tone w 0) p = 0 := by
  simp only [first,tone,zero_mul,w.zero,twice_zero,zero_add]

theorem second_zero (w : Wave K) (p : Panel) : second (tone w 0) p = 0 := by
  simp only [second,tone,zero_mul,w.zero,twice_zero,zero_add]

end Parity

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
