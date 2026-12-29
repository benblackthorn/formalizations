module

public import Cyc22SquareKeelAlone

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

namespace Keel

open Cyc22.Eleven.Fixture.Transport

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Pair

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon

theorem effective {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {X M N : Finset Key} {a b : Key} {u v : Key → ℂ}
    (x : X.card=7) (vsz : 7≤(M∪N).card)
    (nz : (∃ i∈X,u i≠0) ∨ (∃ i∈({a,b}:Finset Key),v i≠0))
    (law : lines q X M N a b u (v a) (v b)) : v a≠0 ∨ v b≠0 := by
  by_cases e : v a=0
  · right
    intro d
    rw [e,d] at law
    have z := pair_zero hq x vsz law
    rcases nz with ⟨i,k,h⟩|⟨i,k,h⟩
    · have p := inverse_at hq X u i
      simp only [z,zero_mul,Finset.sum_const_zero,ite_eq_left k] at p
      exact h (by linear_combination (-1/11)*p)
    · simp only [Finset.mem_insert,Finset.mem_singleton] at k
      rcases k with rfl|rfl
      · exact h e
      · exact h d
  · exact .inl e

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
