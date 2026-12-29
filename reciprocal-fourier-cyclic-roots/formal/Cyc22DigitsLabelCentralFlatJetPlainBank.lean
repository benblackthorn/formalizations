module

public import Cyc22DigitsLabelCentralFlatJetRecover
public import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Affine image of the chosen plain seed. -/
abbrev codePlain (i : Fin 9) (p : F × F) :=
  changeKeys p.1 p.2 (plainSeed i)

/-- All translates and permitted dilations of one plain seed. -/
abbrev seedClass (i : Fin 9) : Finset Keys :=
  (Finset.univ ×ˢ slopes i).image (codePlain i)

/-- Union of the affine families of plain seeds. -/
abbrev plainBank : Finset Keys := Finset.univ.biUnion seedClass
/-- All translated fifth-power palettes of either color. -/
abbrev paletteBank : Finset Keys :=
  Finset.univ.image (fun p : F × Bool => palette p.1 p.2)

theorem class_mem {i : Fin 9} {N : Keys} :
    N ∈ seedClass i ↔ ∃ h a, a ∈ slopes i ∧ changeKeys h a (plainSeed i) = N := by
  rw [seedClass,Finset.mem_image]
  constructor
  · rintro ⟨⟨h,a⟩,ha,e⟩
    exact ⟨h,a,(Finset.mem_product.mp ha).2,e⟩
  · rintro ⟨h,a,ha,e⟩
    exact ⟨(h,a),Finset.mem_product.mpr ⟨Finset.mem_univ h,ha⟩,e⟩

theorem classes_apart :
    Set.PairwiseDisjoint ↑(Finset.univ : Finset (Fin 9)) seedClass := by
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro N hN gN
  obtain ⟨h,a,ha,ea⟩ := class_mem.mp hN
  obtain ⟨k,b,hb,eb⟩ := class_mem.mp gN
  exact hij (recover_plain ha hb (ea.trans eb.symm)).2.1

theorem plain_inj (i : Fin 9) :
    Set.InjOn (codePlain i) ↑((Finset.univ : Keys) ×ˢ slopes i) := by
  rintro ⟨h,a⟩ ha ⟨k,b⟩ hb he
  have hh := recover_plain (h := h) (k := k)
    (Finset.mem_product.mp ha).2 (Finset.mem_product.mp hb).2 he
  exact Prod.ext hh.1 hh.2.2

/-- Number of allowable slopes for each of the nine seed shapes. -/
abbrev slopeCount (i : Fin 9) : ℕ := ![5,5,10,10,5,5,10,10,10] i

theorem count_slopes (i : Fin 9) : (slopes i).card = slopeCount i := by
  have he : (slopes i).card = if powerKey (plainSeed i) 3 = 0 then 5 else 10 := by
    by_cases h : powerKey (plainSeed i) 3 = 0
    · simp only [slopes,ite_eq_left h,colour_size]
    · rw [slopes,ite_eq_right h,ite_eq_right h,Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ,ZMod.card]
  rw [he]
  fin_cases i <;> decide

theorem count_class (i : Fin 9) : (seedClass i).card = 11 * slopeCount i := by
  rw [seedClass,Finset.card_image_of_injOn (plain_inj i),Finset.card_product,
    Finset.card_univ,ZMod.card,count_slopes]

theorem count_plain : plainBank.card = 770 := by
  rw [plainBank,Finset.card_biUnion classes_apart]
  simp only [count_class,Fin.sum_univ_succ,Fin.sum_univ_zero]; decide

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
