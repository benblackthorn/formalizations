module

public import Cyc22PaleyBandEightTieInterpolation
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

namespace SevenFour

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix SevenFive

open Polynomial

open BandSeven.Parity

variable {h : Three} {n c : Panel} {G : F[X]}

theorem Colors.quotient (s : Colors h n c G) (hg : 4 ≤ G.natDegree) :
    ∃ Q : F[X], Q ≠ 0 ∧ Q.natDegree + 8 = 2*G.natDegree ∧
      (G^2-1)*marker h.sites = fieldPoly*Q := by
  have hp : (G^2).natDegree = 2*G.natDegree := by rw [natDegree_pow]
  have h₀ : (G^2-1).natDegree = 2*G.natDegree := by
    rw [natDegree_sub_eq_left_of_natDegree_lt
      (by rw [natDegree_one,hp]; omega : (1:F[X]).natDegree < (G^2).natDegree),hp]
  have hn : G^2-1 ≠ 0 := by
    intro he
    rw [he,natDegree_zero] at h₀
    omega
  have hv : fieldPoly ∣ (G^2-1)*marker h.sites := by
    apply field_divides
    intro t
    rw [eval_mul,eval_sub,eval_pow,eval_one]
    by_cases ht : t ∈ h.sites
    · rw [(marker_at _ _).mpr ht,mul_zero]
    by_cases ht' : t ∈ n.points
    · rw [s.minus t ht']
      ring
    have hc : t ∈ c.points := by
      rw [s.cover,Finset.mem_compl,Finset.mem_union]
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
  exact ⟨Q,hq,by omega,hQ⟩

theorem Colors.factor (s : Colors h n c G) (hs : h.total = 0)
    (hg : G.natDegree = 5) : ∃ y ∈ h.sites, (G^2-1)*(X-C y) = fieldPoly := by
  obtain ⟨Q,hn,hq,hD⟩ := s.quotient (by omega)
  have hq' : Q.natDegree = 2 := by omega
  have hd := differential hg ((marker_card _).trans h.card) hq' hD
  obtain ⟨a,y,z,ha,he⟩ := poly2_exists hq'
  have hv : marker h.sites = (X-C y)*Q := by
    rw [h.polynomial hs,he] at hd ⊢
    exact divide_poly ha hd
  refine ⟨y,(marker_at _ _).mp ?_,?_⟩
  · rw [hv,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul]
  · apply mul_right_cancel₀ hn
    rw [mul_assoc,← hv,hD]

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
