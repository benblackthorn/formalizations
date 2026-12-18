module

public import ConductorDescent.Interval.Small.Eight.Representatives

/-!
# Three products or none between the full triangles
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

open Finset
open scoped Classical

universe u v

variable {G : Type u} [Group G] [Fintype G] {Q : Type v} [CommGroup Q] [Fintype Q]
variable {k : ℕ} {A B : G → ℂ} {ξ : ℂ}
open Boundary SmallNorm
open NineSites (probeWeight)
variable {t : G} {d : ℂ} (C : Chart G Q)

namespace Letters

variable (s : Letters ξ A)

omit [Fintype Q] in
theorem three_hits (h : IsPrimitiveRoot ξ 105) (ho : Odd k)
    (ha : IsRow k A) (eq : s.n = 700) (sp : Spread (C.tag s.site))
    (nt : t ≠ 1) (ker : C.π t = 1) (nd : d ≠ 1) : hits A t d = 0 ∨ hits A t d = 3 := by
  have left := s.valid ha eq
  have apart := EightSites.disjoint ho left.1 left.2 s.sep.2.2
  have view (i : Fin 8) :
      A (s.site i * t) ^ 105 = s.phases (complement i) ^ 105 := by
    have turn := s.blocks h eq (s.site.symm (s.site i * t))
    rw [Equiv.apply_symm_apply,C.partner s.site sp nt ker] at turn
    exact turn
  have read : hits A t d = ∑ i : Fin 8,
      if s.phases (part i) ^ 105 / s.phases (complement i) ^ 105 = d then 1 else 0 := by
    rw [hits,← s.site.sum_comp]
    simp only [s.blocks h eq,view]
  rw [read,Fin.sum_univ_eight]
  by_cases l : s.a ^ 105 / s.b ^ 105 = d
  · have r : s.b ^ 105 / s.a ^ 105 ≠ d := fun e => apart (l.trans e.symm)
    right
    simp [part,complement,phases,nd.symm,l,r]
  by_cases r : s.b ^ 105 / s.a ^ 105 = d
  · right
    simp [part,complement,phases,nd.symm,l,r]
  left
  simp [part,complement,phases,nd.symm,l,r]

theorem zero_hits (h : IsPrimitiveRoot ξ 105) (eq : s.n = 0) (nd : d ≠ 1) :
    hits A t d = 0 := by
  simp only [hits,s.single_color h eq,div_one,ite_eq_right nd.symm,sum_const_zero]

end Letters

end ConductorDescent.Interval.Small.EightSites
