module

public import Cyc22PaleySixFieldDivision
public import Cyc22PaleySixFieldPhase
public import Cyc22PaleySixFieldQuintic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField.Lacuna

/-- The only cancellation is by the nonzero leading amplitude.
In particular, a shifted zero site is admissible. -/
theorem eliminate (L : Lacuna) (q : C22ProjectiveRoot) (r : Five)
    (hc : r.keys.card = 5) (hl : L.live) (hz : L.clears q r.keys) (hs : L.sign = 0) :
    readAt (capWave q) r.major = readAt (capWave q) r.minor := by
  have hn := L.top hc hl hz
  obtain ⟨ha,hb,hc',h₃,hd⟩ := L.quotient q r hc hz
  have ht : L.beta q r = L.e + L.f*r.sym1 (capWave q) := rfl
  rw [sign] at hs
  simp only [Five.major,Five.minor,read_append,wave_mix,Five.wave_one,Five.wave_two,
    Five.wave_three,Five.wave_four,Five.wave_five]
  apply mul_left_cancel₀ hn
  linear_combination
    (r.sym2 (capWave q))*(hs-ha+hb+hc'-hd+ht) +
      (1-r.sym5 (capWave q)-r.sym4 (capWave q)+r.sym3 (capWave q)-
        r.sym1 (capWave q))*h₃

/-- Two independently realized signs, but one q, one r and one scale. -/
theorem joint_template (q : C22ProjectiveRoot) (r : Five) (h : F)
    (hc : r.keys.card = 5) (hh : h ≠ 0)
    (hz : ∀ s : F, s = 1 ∨ s = -1 →
      (r.shift h s).keys.card = 5 ∧ ∃ L : Lacuna,
        L.live ∧ L.clears q (r.shift h s).keys ∧ L.sign = 0) :
    r.keys = Five.normC := by
  have hs (s : F) (he : s = 1 ∨ s = -1) : r.hit q h s := by
    obtain ⟨hk,L,hl,hw,hu⟩ := hz s he
    exact L.eliminate q _ hk hl hw hu
  exact r.template hh (hs 1 (.inl rfl)) (hs (-1) (.inr rfl)) hc

end SixField.Lacuna

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
