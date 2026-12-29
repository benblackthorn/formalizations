module

public import Cyc22ReverseQuarticMoments
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Translation preserves the punctured field product with the same sign of every difference. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
namespace Quartic

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

theorem not_root {S : Keys} {x : F} (hx : x ∉ S) : rootProduct S x ≠ 0 := by
  induction S using Finset.induction_on with
  | empty => simp [rootProduct]
  | @insert a S ha ih =>
    simp only [Finset.mem_insert,not_or] at hx
    rw [rootProduct, Finset.prod_insert ha]
    exact mul_ne_zero (sub_ne_zero.mpr hx.1) (ih hx.2)

/-- Product of differences from all residues except the evaluation point. -/
@[expose] def punctured (x : F) : F := rootProduct (Finset.univ.erase x) x

theorem punctured_ne (x : F) : punctured x ≠ 0 :=
  not_root (Finset.notMem_erase _ _)

theorem punctured_same (x y : F) : punctured x = punctured y := by
  unfold punctured rootProduct
  refine Finset.prod_bij (fun a _ => a + (y-x)) ?_ ?_ ?_ ?_
  · intro a ha
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
    intro he
    apply (Finset.mem_erase.mp ha).1
    calc a = a + (y-x) - (y-x) := (add_sub_cancel_right _ _).symm
         _ = x := by rw [he]; ring
  · intro a _ b _ he
    exact add_right_cancel he
  · intro b hb
    refine ⟨b - (y-x), Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩,sub_add_cancel _ _⟩
    intro he
    apply (Finset.mem_erase.mp hb).1
    calc b = b - (y-x) + (y-x) := (sub_add_cancel _ _).symm
         _ = y := by rw [he]; ring
  · intro a _
    ring

end Quartic
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
end
