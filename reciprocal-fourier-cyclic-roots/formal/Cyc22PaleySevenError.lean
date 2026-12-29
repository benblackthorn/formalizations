module

public import Cyc22PaleySevenGaps
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Filter

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenField

/-- Transform of the first signal adjusted by signed terms from the second. -/
@[expose] def remainderAt (q : C22ProjectiveRoot) (A B : Signal) (P N : Keys) (r : F) :
    ℂ := ft q A r + (if r ∈ P then ft q B r else 0) -
      (if r ∈ N then ft q B r else 0)

theorem remainder_kill {q : C22ProjectiveRoot} {X C D P N : Keys} {y r : F}
    {A B : Signal} (hp : C ⊆ P) (hn : D ⊆ N) (hd : Disjoint P N)
    (v : ChannelsAt q X {y} C D A B) (hr : r ∈ C ∪ D) :
    remainderAt q A B P N r = 0 := by
  rcases Finset.mem_union.mp hr with u|u
  · have ht := v.plus r u
    have hh : r ∉ N := fun h => Finset.disjoint_left.mp hd (hp u) h
    rw [ft_add,Pi.add_apply] at ht
    rw [remainderAt,ite_eq_left (hp u),ite_eq_right hh,sub_zero,ht]
  · have ht := v.minus r u
    have hh : r ∉ P := fun h => Finset.disjoint_left.mp hd h (hn u)
    rw [ft_sub,Pi.sub_apply] at ht
    rw [remainderAt,ite_eq_right hh,ite_eq_left (hn u),add_zero,ht]

private theorem evaluate_part (f : F → ℂ) (P : Keys) :
    (∑ r : F, if r ∈ P then f r else 0) = ∑ r ∈ P, f r := by
  rw [← Finset.sum_filter]
  have he : Finset.univ.filter (fun r => r ∈ P) = P := by
    apply Finset.ext
    intro x
    simp
  rw [he]

theorem remainder_sum {q : C22ProjectiveRoot} {X C D : Keys} {y x : F}
    {A B : Signal} (v : ChannelsAt q X {y} C D A B)
    (hx : x ∉ X) (h : F) (P N : Keys) :
    (∑ r : F, remainderAt q A B P N r * capWave q ((h-r)*x)) =
      B y * capWave q (h*y) * signedWave q (recentre h P) (recentre h N) (y-x) := by
  calc
    _ = ∑ r : F, (probe q A h x r + (if r ∈ P then probe q B h x r else 0) -
        (if r ∈ N then probe q B h x r else 0)) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hp : r ∈ P <;> by_cases hn : r ∈ N <;>
        simp [remainderAt,hp,hn,probe,sub_mul,add_mul]
    _ = _ := by
      rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,probe_zero q v.left h hx,
        zero_add,evaluate_part,evaluate_part,signedWave,probe_spectrum q v.right]

end SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
