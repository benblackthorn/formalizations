module

public import Cyc22PaleyBandEightFifthInterpolate
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFive

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix

open Polynomial

variable {h n : Three} {G : F[X]}

theorem Signs.quotient (s : Signs h n G) :
    ∃ Q : F[X], Q.natDegree = 2 ∧
      (G^2-1) * marker h.sites = fieldPoly * Q := by
  have hp : (G^2).natDegree = 10 := by rw [natDegree_pow,s.degree]
  have h₀ : (G^2-1).natDegree = 10 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt
      (by rw [natDegree_one,hp]; decide : (1:F[X]).natDegree < (G^2).natDegree),hp]
  have hn : G^2-1 ≠ 0 := by
    intro he
    rw [he,natDegree_zero] at h₀
    omega
  have hv : fieldPoly ∣ (G^2-1) * marker h.sites := by
    apply field_divides
    intro t
    rw [eval_mul,eval_sub,eval_pow,eval_one]
    by_cases ht : t ∈ h.sites
    · rw [(marker_at _ _).mpr ht,mul_zero]
    by_cases ht' : t ∈ n.sites
    · rw [s.minus t ht']
      ring
    have hc : t ∈ large h n := by
      rw [large,Finset.mem_compl,Finset.mem_union]
      exact not_or.mpr ⟨ht,ht'⟩
    rw [s.plus t hc]
    ring
  obtain ⟨Q,hQ⟩ := hv
  have hq : Q ≠ 0 := by
    intro e
    exact mul_ne_zero hn (marker_live h.sites) (by rw [hQ,e,mul_zero])
  have hd := congrArg natDegree hQ
  rw [natDegree_mul hn (marker_live _),natDegree_mul field_live hq,
    h₀,marker_card,h.card,field_degree] at hd
  exact ⟨Q,by omega,hQ⟩

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
