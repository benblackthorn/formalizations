module

public import Cyc22PaleyBandSixPeriod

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

namespace Balanced

open Residues (period delta)

/-- Positive triple of residues five, two and four. -/
@[expose] def plusKeys : Keys := {5,2,4}
/-- Negative triple of residues minus four, minus two and minus five. -/
@[expose] def minusKeys : Keys := {-4,-2,-5}

/-- Period sum at shifts of three less the sum at shifts of one. -/
@[expose] def value (f : F → ℂ) (v : F) :=
  -(period f (v-1) + period f (v+1)) +
    (period f (v-3) + period f (v+3))

theorem plus_value (f : F → ℂ) {v : F} (h : v ∈ plusKeys) :
    value f v = -delta f := by
  obtain ⟨h₃,_,h₅,h₄,h₃',h₉',h₅',h₄'⟩ := Residues.period_card f
  simp only [plusKeys,Finset.mem_insert,Finset.mem_singleton] at h
  unfold value delta
  rcases h with h|h|h <;> subst v
  · rw [show (5:F)-1 = 4 by decide,show (5:F)+1 = -5 by decide,
      show (5:F)-3 = -9 by decide,show (5:F)+3 = -3 by decide,
      h₄,h₅',h₉',h₃']
    ring
  · rw [show (2:F)-1 = 1 by decide,show (2:F)+1 = 3 by decide,
      show (2:F)-3 = -1 by decide,show (2:F)+3 = 5 by decide,h₃,h₅]
    ring
  · rw [show (4:F)-1 = 3 by decide,show (4:F)+1 = 5 by decide,
      show (4:F)-3 = 1 by decide,show (4:F)+3 = -4 by decide,h₃,h₅,h₄']
    ring

theorem minus_value (f : F → ℂ) {v : F} (h : v ∈ minusKeys) :
    value f v = delta f := by
  let g (u : F) := f (-u)
  have he (t : F) : period g t = period f (-t) := by
    simp only [period,g,neg_mul]
  have hr : -v ∈ plusKeys := by
    simp only [minusKeys,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with h|h|h <;> subst v <;> decide
  have hx := plus_value g hr
  simp only [value,delta,he] at hx
  rw [show -(-v-1) = v+1 by ring,show -(-v+1) = v-1 by ring,
    show -(-v-3) = v+3 by ring,show -(-v+3) = v-3 by ring,neg_neg] at hx
  unfold value delta
  linear_combination hx

end Balanced

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
