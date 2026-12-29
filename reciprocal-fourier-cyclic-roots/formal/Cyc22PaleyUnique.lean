module

public import Cyc22PaleyClassification
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

private theorem major_unique {y : F} {b d : Bool} (e : majorKeys y b = majorKeys y d) :
    b = d := by
  have h := congrArg (fun P : Keys => reflectKeys y Pᶜ) e
  simp only [majorKeys,compl_compl,reflect_twice] at h
  exact colour_unique h

theorem row_injective : Function.Injective rowCode := by
  rintro ⟨y,b,o⟩ ⟨z,d,p⟩ e
  have he := congrArg (fun U => keys U 0) e
  have ho := congrArg (fun U => keys U 1) e
  cases o <;> cases p <;>
    simp only [rowCode,pack_even,pack_odd] at he ho
  · have hy := Finset.singleton_inj.mp ho
    subst z
    rw [major_unique he]
  · have hc := congrArg Finset.card he
    rw [major_size,Finset.card_singleton] at hc
    exact ((by decide : (6 : ℕ) ≠ 1) hc).elim
  · have hc := congrArg Finset.card he
    rw [major_size,Finset.card_singleton] at hc
    exact ((by decide : (1 : ℕ) ≠ 6) hc).elim
  · have hy := Finset.singleton_inj.mp he
    subst z
    rw [major_unique ho]

theorem hole_unique {C D : Keys} {h k : F} (a : OneHole C D h) (b : OneHole C D k) :
    h = k := by
  by_contra hn
  have hh : h ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hn,Finset.mem_univ _⟩
  rw [← b.all_but,a.all_but] at hh
  exact Finset.notMem_erase _ _ hh

theorem col_injective : Function.Injective colCode := by
  rintro ⟨h,c⟩ ⟨k,d⟩ e
  have he := congrArg (fun V => keys V 0) e
  have ho := congrArg (fun V => keys V 1) e
  simp only [colCode,pack_even,pack_odd] at he ho
  have ha := colour_hole h c
  rw [he,ho] at ha
  have hk := hole_unique ha (colour_hole k d)
  subst k
  have hc := congrArg (recentre h) he
  rw [recentre_unshift,recentre_unshift] at hc
  rw [colour_unique hc]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
