module

public import Cyc22PaleyBandEightTieDivisor
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Operations

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFour

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix SevenFive

open Polynomial

open BandSeven.Parity

variable {h : Three} {n c : Panel} {G : F[X]}

private theorem constant_divisor {z : F} (hs : h.total = 0)
    (hg : G.natDegree = 4)
    (hd : G ∣ derivative (marker h.sites)*C z -
      marker h.sites*derivative (C z) - (C z)^2) : z = 0 := by
  rw [derivative_C,mul_zero,sub_zero] at hd
  have he : derivative (marker h.sites)*C z - (C z)^2 = 0 := by
    by_contra hn
    obtain ⟨W,hw⟩ := hd
    have hv : G ≠ 0 := fun e => hn (by rw [hw,e,zero_mul])
    have hl : W ≠ 0 := fun e => hn (by rw [hw,e,mul_zero])
    have hdeg : (derivative (marker h.sites)).natDegree ≤ 2 :=
      (natDegree_derivative_le _).trans (by rw [marker_card,h.card])
    have hu : (derivative (marker h.sites)*C z - (C z)^2).natDegree ≤ 2 := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact natDegree_mul_le.trans (by rw [natDegree_C]; omega)
      · rw [natDegree_pow,natDegree_C]; decide
    rw [hw,natDegree_mul hv hl,hg] at hu
    omega
  have hp : derivative (marker h.sites)*C z - (C z)^2 =
      C (3*z)*X^2 + C (h.second*z-z^2) := by
    rw [h.polynomial hs,d_poly3]
    simp only [map_mul,map_pow,map_ofNat,map_sub]
    ring
  rw [hp] at he
  have hz : 3*z = 0 := by
    simpa only [coeff_add,coeff_C_mul_X_pow,coeff_C,coeff_zero,
      ite_true, ite_eq_right (by decide : (2 : ℕ) ≠ 0),add_zero] using
      congrArg (fun W : F[X] => W.coeff 2) he
  exact (mul_eq_zero.mp hz).resolve_left (by decide)

theorem Colors.not_four (s : Colors h n c G) (hs : h.total = 0) : G.natDegree ≠ 4 := by
  intro hg
  obtain ⟨Q,hn,hq,hD⟩ := s.quotient (by omega)
  have he := eq_C_of_natDegree_eq_zero (show Q.natDegree = 0 by omega)
  have hd := differential_divisor hD
  rw [he] at hd
  have hz := constant_divisor hs hg hd
  exact hn (he.trans (by rw [hz,map_zero]))

theorem no_three_zeros (hs : h.total = 0) (hd : Disjoint h.sites n.points)
    (hc : c.points = (h.sites ∪ n.points)ᶜ) (h₀ : tide h n.points 0 = 0)
    (h₁ : tide h n.points 1 = 0) : tide h n.points 2 ≠ 0 := by
  intro h₂
  have s := interpolated hs hd hc h₀
  apply s.not_four hs
  rw [color_degree s]
  simp [numerator,poly2,h₁,h₂]

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
