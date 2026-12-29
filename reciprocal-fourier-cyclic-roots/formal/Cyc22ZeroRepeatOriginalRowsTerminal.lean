module

public import Cyc22ZeroRepeatActualFrameGradeTwoReadback
public import Cyc22BandEightConstantActualQuintic
import Mathlib.Algebra.BigOperators.Fin

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows

open scoped BigOperators Classical
open AdjFold.Twelve (opp)
open AdjFold.Twelve.DoubleIndex (Pairs)
open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
open RF.CyclicRootRoles.At22.ZeroRepeat (OrderedThreeFrame)
attribute [local instance] primeFact

attribute [local irreducible] rows

private theorem omitted_power_two_of_e2 {S : Finset K} (r : OmittedFive S)
    (hS : S.card = 5) (δ y : K) (he : r.e2 = δ^2-y^2) :
    r.p2 = 2*(y^2-δ^2) := by
  have h : r.p2+2*r.e2 = (∑ i, r.t i)^2 := by
    simp only [OmittedFive.p2,OmittedFive.e2,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,
          show (0 : Fin 4).succ = 1 by rfl, show (0 : Fin 3).succ.succ = 2 by rfl,
          show (0 : Fin 2).succ.succ.succ = 3 by rfl,
          show (0 : Fin 1).succ.succ.succ.succ = 4 by rfl]
    ring
  rw [r.sum_zero hS,he] at h
  linear_combination h

private theorem omitted_power_three_of_e3 {S : Finset K} (r : OmittedFive S)
    (hS : S.card = 5) (δ y : K) (h2 : r.p2 = 2*(y^2-δ^2))
    (he : r.e3 = 2*δ*(δ^2-y^2)) :
    3*r.p3 = 2*δ*r.p2 := by
  rw [r.newton_three hS,he,h2]
  have hchar : (22 : K) = 0 := by decide
  linear_combination δ*(δ^2-y^2)*hchar

/-- Read the two minority values at their original ordered Y positions.
A shared residue with any other column tag is immaterial. -/
private theorem minority_pair_shape {Y : Finset K} (e : Fin 2 ≃ ↥Y)
    (o δ y : K) (h0 : (e 0).val = o+δ+y) (h1 : (e 1).val = o+δ-y) :
    y ≠ 0 ∧ Y = {o+δ-y,o+δ+y} := by
  have ne : (e 0).val ≠ (e 1).val := fun t => (by decide : (0 : Fin 2) ≠ 1)
    (e.injective (Subtype.ext t))
  refine ⟨?_,?_⟩
  · intro hy
    apply ne
    rw [h0,h1,hy,add_zero,sub_zero]
  · ext x
    simp only [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := e.surjective (⟨x,hx⟩ : ↥Y)
      have eq : (e i).val = x := congrArg Subtype.val hi
      fin_cases i
      · exact Or.inr (eq.symm.trans h0)
      · exact Or.inl (eq.symm.trans h1)
    · rintro (rfl | rfl)
      · rw [← h1]
        exact (e 1).property
      · rw [← h0]
        exact (e 0).property

/-- Terminal specialization on the same row set and its same center. This
takes only the actual row-grade conclusions; it asserts no positivity converse. -/
theorem original_rows_of_transported_elementary_grades
    {U : Shore} (a : Fin 2) (p : Pairs) (hm : keys U (opp a) = p.val)
    (S : Finset K) (r : OmittedFive S) (hS : S.card = 5)
    (rowSet : S = (keys U a)ᶜ) (o δ y : K) (center : o = omittedCenter S)
    (Y : Fin 2 ≃ ↥(keys U (opp a)))
    (y0 : (Y 0).val = o+δ+y) (y1 : (Y 1).val = o+δ-y)
    (e2 : r.e2 = δ^2-y^2) (e3 : r.e3 = 2*δ*(δ^2-y^2))
    (e4 : r.e4 = (δ^2-y^2)*(7*δ^2-5*y^2)) :
    U ∈ rows := by
  subst S
  subst o
  obtain ⟨hy,shape⟩ := minority_pair_shape Y _ δ y y0 y1
  have p2 := omitted_power_two_of_e2 r hS δ y e2
  have p3 := omitted_power_three_of_e3 r hS δ y p2 e3
  exact original_rows_of_actual_grades a p r δ y hy hm (hm.symm.trans shape)
    hS e2 p2 p3 e4

/-- Same OrderedThreeFrame row object used in actual relative grades 2–4.
Its physical row-set and Y-slot bindings, not new coordinates, enter the
existing exact quintic classifier. -/
theorem original_rows_of_ordered_three_frame
    {U : Shore} (a : Fin 2) (p : Pairs) (hm : keys U (opp a) = p.val)
    (z : Fin 5 → K) (H N : Fin 3 → K) (o oC eps δ y : K)
    (R : OrderedThreeFrame z H N o oC eps)
    (rowSet : R.rowSet = (keys U a)ᶜ) (center : o = omittedCenter R.rowSet)
    (Y : Fin 2 ≃ ↥(keys U (opp a)))
    (y0 : (Y 0).val = o+δ+y) (y1 : (Y 1).val = o+δ-y)
    (e2 : R.r.e2 = δ^2-y^2) (e3 : R.r.e3 = 2*δ*(δ^2-y^2))
    (e4 : R.r.e4 = (δ^2-y^2)*(7*δ^2-5*y^2)) :
    U ∈ rows :=
  original_rows_of_transported_elementary_grades a p hm R.rowSet R.r R.cardR rowSet
    o δ y center Y y0 y1 e2 e3 e4

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
