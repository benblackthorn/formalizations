module

public import Cyc22PaleyBandSevenSingleBetaMotion

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

namespace Reciprocal

/-- Unit value at zero and zeros at the first two opposite pairs. -/
abbrev Initial (g : Signal) : Prop :=
  g 0 = 1 ∧ g 1 = 0 ∧ g (-1) = 0 ∧ g 2 = 0 ∧ g (-2) = 0

theorem initial_exists (q : C22ProjectiveRoot) {s : F} (hs : s ≠ 0) :
    ∃ A : Signal, Within (orbit s) A ∧ Initial (ft q A) := by
  obtain ⟨A,hA,he⟩ := five_initial q (orbit_size hs) (-2)
    (fun n => if n = 2 then 1 else 0)
  have h₀ : ft q A (-2+0) = 0 := he 0 (by decide)
  have h₁ : ft q A (-2+1) = 0 := he 1 (by decide)
  have h₂ : ft q A (-2+2) = 1 := he 2 (by decide)
  have h₃ : ft q A (-2+3) = 0 := he 3 (by decide)
  have h₄ : ft q A (-2+4) = 0 := he 4 (by decide)
  rw [add_zero] at h₀
  rw [show (-2:F)+1 = -1 by ring] at h₁
  rw [neg_add_cancel] at h₂
  rw [show (-2:F)+3 = 1 by ring] at h₃
  rw [show (-2:F)+4 = 2 by ring] at h₄
  exact ⟨A,hA,h₂,h₃,h₁,h₄,h₀⟩

theorem spin_initial {q : C22ProjectiveRoot} {A : Signal} (s : F)
    (h : Initial (ft q A)) : Initial (spun q s A) := by
  obtain ⟨h₀,h₁,hn,h₂,hm⟩ := h
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [spun,h₀,zero_mul,capWave_zero,one_mul]
  · rw [spun,h₁,zero_mul]
  · rw [spun,hn,zero_mul]
  · rw [spun,h₂,zero_mul]
  · rw [spun,hm,zero_mul]

theorem both_sides {a b : ℂ} {g : Signal}
    (h : Initial g) (r : Reversible a b g) :
    g 3 = b ∧ g (-3) = b ∧ g 4 = a*(b-1) ∧ g (-4) = a*(b-1) := by
  obtain ⟨h₀,h₁,hn,h₂,hm⟩ := h
  have hr := r (-2)
  have hl := r (-3)
  rw [show (-2:F)+5 = 3 by ring,show (-2:F)+4 = 2 by ring,
    show (-2:F)+3 = 1 by ring,neg_add_cancel,show (-2:F)+1 = -1 by ring,
    h₂,h₁,h₀,hn,hm] at hr
  rw [show (-3:F)+5 = 2 by ring,show (-3:F)+4 = 1 by ring,
    neg_add_cancel,show (-3:F)+2 = -1 by ring,show (-3:F)+1 = -2 by ring,
    h₂,h₁,h₀,hn,hm] at hl
  have h₃ : g 3 = b := by linear_combination hr
  have h₃' : g (-3) = b := by linear_combination -hl
  refine ⟨h₃,h₃',?_,?_⟩
  · have hv := r (-1)
    rw [show (-1:F)+5 = 4 by ring,show (-1:F)+4 = 3 by ring,
      show (-1:F)+3 = 2 by ring,show (-1:F)+2 = 1 by ring,neg_add_cancel,
      h₃,h₂,h₁,h₀,hn] at hv
    linear_combination hv
  · have hv := r (-4)
    rw [show (-4:F)+5 = 1 by ring,neg_add_cancel,show (-4:F)+3 = -1 by ring,
      show (-4:F)+2 = -2 by ring,show (-4:F)+1 = -3 by ring,
      h₁,h₀,hn,hm,h₃'] at hv
    linear_combination -hv

end Reciprocal

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
