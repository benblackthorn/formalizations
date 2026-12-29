module

public import Cyc22RestBoard

/-! The leading signed eight-row system has zero kernel. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Seed
open IntegralJet
open Polynomial

attribute [local instance] primeFact

theorem wide_zero {a b : F} (h : Good a b) (w : Fin 8 → F)
    (r : ∀ i : Fin 8, wide w (select8 a b i).site +
      ((-5 : F) * (select8 a b i).side) * narrow w (select8 a b i).site = 0) :
    ∀ i, w i = 0 := by
  have p₀ : wide w a + (-5*(↑(1:ℤ):F))*narrow w a = 0 := r 0
  have p₁ : wide w b + (-5*(↑(1:ℤ):F))*narrow w b = 0 := r 1
  have m₀ : wide w a + (-5*(↑(-1:ℤ):F))*narrow w a = 0 := r 5
  have m₁ : wide w b + (-5*(↑(-1:ℤ):F))*narrow w b = 0 := r 6
  have diff (t : F) (e : wide w t + (-5*(↑(1:ℤ):F))*narrow w t = 0)
      (o : wide w t + (-5*(↑(-1:ℤ):F))*narrow w t = 0) : narrow w t = 0 := by
    simp only [Int.cast_neg, Int.cast_one] at e o
    refine (mul_eq_zero.mp (show (10:F)*narrow w t = 0 from ?_)).resolve_left
      (by decide : (10:F) ≠ 0)
    calc
      _ = (wide w t+(-5*(-1))*narrow w t) - (wide w t+(-5*1)*narrow w t) := by ring
      _ = 0 := by rw [o,e,sub_self]
  obtain ⟨h₇,h₆⟩ := linear_coeff (L := w 7) (M := w 6) h.apart
    (diff a p₀ m₀) (diff b p₁ m₁)
  have g (i : Fin 8) : wide w (select8 a b i).site = 0 := by
    simpa only [narrow,h₇,h₆,zero_mul,add_zero,mul_zero] using r i
  let S := insert (-1) (bright a b)
  have hw (z : F) (hz : z ∈ S) : wide w z = 0 := by
    simp only [S,bright,pole,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact g 7
    · exact g 0
    · exact g 1
    · exact g 2
    · exact g 3
    · exact g 4
  let d := fun n : ℕ => w ⟨n%8, Nat.mod_lt _ (by decide)⟩
  have hv (z : F) (hz : z ∈ S) : view d 6 z = 0 := by
    simp only [view,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,
      mul_one,pow_one]
    exact hw z hz
  have hz := IntegralJet.test d (le_of_eq h.six.symm) hv
  intro i
  fin_cases i
  · exact hz 0 (by decide)
  · exact hz 1 (by decide)
  · exact hz 2 (by decide)
  · exact hz 3 (by decide)
  · exact hz 4 (by decide)
  · exact hz 5 (by decide)
  · exact h₆
  · exact h₇

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top
