module

public import Cyc22ZeroRepeatActualCenteredLongFourth
public import Cyc22ZeroRepeatSortedImages
public import Cyc22ZeroRepeatActualSelectedMinor
import Mathlib.Algebra.Polynomial.Coeff

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

public section

namespace RF.CyclicRootRoles.At22.ZeroRepeat

open Polynomial Matrix
open scoped BigOperators Classical
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
  (longFourthSelected OmittedFive level actual_centered_long_fourth_coeff_of_extraction)

noncomputable section

private def fourteenSets : Finset (Finset (Fin 9)) :=
  {{0,1,2,3,8}, {0,1,2,4,7}, {0,1,2,5,6}, {0,1,3,4,6}, {0,2,3,4,5}}

/-- Pure exponent gate, with no enumeration of physical keys or masks. -/
private theorem fourteen_gate :
    (((Finset.univ : Finset (Fin 9)).powersetCard 5).filter fun s => subsetDegree s = 14) =
      fourteenSets := by decide

private def at14 (z L : Fin 5 → F) (s : Finset (Fin 9)) : F :=
  if hs : s.card = 5 then
    if subsetDegree s = 14 then
      let e := (s.orderEmbOfFin hs).toEmbedding
      (selectedNodeMinor z e).det * (exponentFactorialWeight e * (selectedNodeMinor L e).det)
    else 0
  else 0

private theorem selected_coeff_at14 (z L : Fin 5 → F) (s : ↥exponentImages) :
    (((rowPowers z).submatrix id (sortedImageEmbedding s)).det *
      ((columnPowers L).submatrix (sortedImageEmbedding s) id).det).coeff 14 =
      at14 z L s.val := by
  have hc := exponentImage_card s
  rw [actual_selected_minor_term,sortedImageEmbedding_eq s hc,at14,dite_eq_left hc,
    mul_comm,Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coeff_monomial_apply]
  change (if 14 = (∑ i : Fin 5, (s.val.orderEmbOfFin hc i).val) then _ else 0) = _
  rw [sorted_tuple_degree]
  by_cases hd : subsetDegree s.val = 14
  · simp [hd]
  · simp [hd,Ne.symm hd]

private theorem term01238 (z L : Fin 5 → F) :
    at14 z L {0,1,2,3,8} =
      (288 : F)⁻¹*((mono5 z ![0,1,2,3,8]).det*(mono5 L ![0,1,2,3,8]).det*(1680 : F)⁻¹) := by
  let s : Finset (Fin 9) := {0,1,2,3,8}
  let hs : s.card = 5 := by decide
  let e := (s.orderEmbOfFin hs).toEmbedding
  let f : Fin 5 → Fin 9 := ![0,1,2,3,8]
  have hf : f = s.orderEmbOfFin hs :=
    Finset.orderEmbOfFin_unique hs (by intro j; fin_cases j <;> decide +kernel)
      (by intro a b; fin_cases a <;> fin_cases b <;> decide +kernel)
  have he (j : Fin 5) : e j = f j := (congrFun hf j).symm
  have nodes (v : Fin 5 → F) : selectedNodeMinor v e = mono5 v ![0,1,2,3,8] := by
    ext i j
    have read : (e j).val = (![0,1,2,3,8] : Fin 5 → ℕ) j := by
      rw [he]
      fin_cases j <;> decide +kernel
    simp [selectedNodeMinor,mono5,read]
  have weight : exponentFactorialWeight e = (288 : F)⁻¹*(1680 : F)⁻¹ := by
    simp only [exponentFactorialWeight, he]
    decide +kernel
  change at14 z L s = _
  rw [at14,dite_eq_left hs,ite_eq_left (by decide : subsetDegree s = 14)]
  change (selectedNodeMinor z e).det *
    (exponentFactorialWeight e * (selectedNodeMinor L e).det) = _
  rw [nodes,nodes,weight]
  ring

private theorem term01247 (z L : Fin 5 → F) :
    at14 z L {0,1,2,4,7} =
      (288 : F)⁻¹*((mono5 z ![0,1,2,4,7]).det*(mono5 L ![0,1,2,4,7]).det*(840 : F)⁻¹) := by
  let s : Finset (Fin 9) := {0,1,2,4,7}
  let hs : s.card = 5 := by decide
  let e := (s.orderEmbOfFin hs).toEmbedding
  let f : Fin 5 → Fin 9 := ![0,1,2,4,7]
  have hf : f = s.orderEmbOfFin hs :=
    Finset.orderEmbOfFin_unique hs (by intro j; fin_cases j <;> decide +kernel)
      (by intro a b; fin_cases a <;> fin_cases b <;> decide +kernel)
  have he (j : Fin 5) : e j = f j := (congrFun hf j).symm
  have nodes (v : Fin 5 → F) : selectedNodeMinor v e = mono5 v ![0,1,2,4,7] := by
    ext i j
    have read : (e j).val = (![0,1,2,4,7] : Fin 5 → ℕ) j := by
      rw [he]
      fin_cases j <;> decide +kernel
    simp [selectedNodeMinor,mono5,read]
  have weight : exponentFactorialWeight e = (288 : F)⁻¹*(840 : F)⁻¹ := by
    simp only [exponentFactorialWeight, he]
    decide +kernel
  change at14 z L s = _
  rw [at14,dite_eq_left hs,ite_eq_left (by decide : subsetDegree s = 14)]
  change (selectedNodeMinor z e).det *
    (exponentFactorialWeight e * (selectedNodeMinor L e).det) = _
  rw [nodes,nodes,weight]
  ring

private theorem term01256 (z L : Fin 5 → F) :
    at14 z L {0,1,2,5,6} =
      (288 : F)⁻¹*((mono5 z ![0,1,2,5,6]).det*(mono5 L ![0,1,2,5,6]).det*(600 : F)⁻¹) := by
  let s : Finset (Fin 9) := {0,1,2,5,6}
  let hs : s.card = 5 := by decide
  let e := (s.orderEmbOfFin hs).toEmbedding
  let f : Fin 5 → Fin 9 := ![0,1,2,5,6]
  have hf : f = s.orderEmbOfFin hs :=
    Finset.orderEmbOfFin_unique hs (by intro j; fin_cases j <;> decide +kernel)
      (by intro a b; fin_cases a <;> fin_cases b <;> decide +kernel)
  have he (j : Fin 5) : e j = f j := (congrFun hf j).symm
  have nodes (v : Fin 5 → F) : selectedNodeMinor v e = mono5 v ![0,1,2,5,6] := by
    ext i j
    have read : (e j).val = (![0,1,2,5,6] : Fin 5 → ℕ) j := by
      rw [he]
      fin_cases j <;> decide +kernel
    simp [selectedNodeMinor,mono5,read]
  have weight : exponentFactorialWeight e = (288 : F)⁻¹*(600 : F)⁻¹ := by
    simp only [exponentFactorialWeight, he]
    decide +kernel
  change at14 z L s = _
  rw [at14,dite_eq_left hs,ite_eq_left (by decide : subsetDegree s = 14)]
  change (selectedNodeMinor z e).det *
    (exponentFactorialWeight e * (selectedNodeMinor L e).det) = _
  rw [nodes,nodes,weight]
  ring

private theorem term01346 (z L : Fin 5 → F) :
    at14 z L {0,1,3,4,6} =
      (288 : F)⁻¹*((mono5 z ![0,1,3,4,6]).det*(mono5 L ![0,1,3,4,6]).det*(360 : F)⁻¹) := by
  let s : Finset (Fin 9) := {0,1,3,4,6}
  let hs : s.card = 5 := by decide
  let e := (s.orderEmbOfFin hs).toEmbedding
  let f : Fin 5 → Fin 9 := ![0,1,3,4,6]
  have hf : f = s.orderEmbOfFin hs :=
    Finset.orderEmbOfFin_unique hs (by intro j; fin_cases j <;> decide +kernel)
      (by intro a b; fin_cases a <;> fin_cases b <;> decide +kernel)
  have he (j : Fin 5) : e j = f j := (congrFun hf j).symm
  have nodes (v : Fin 5 → F) : selectedNodeMinor v e = mono5 v ![0,1,3,4,6] := by
    ext i j
    have read : (e j).val = (![0,1,3,4,6] : Fin 5 → ℕ) j := by
      rw [he]
      fin_cases j <;> decide +kernel
    simp [selectedNodeMinor,mono5,read]
  have weight : exponentFactorialWeight e = (288 : F)⁻¹*(360 : F)⁻¹ := by
    simp only [exponentFactorialWeight, he]
    decide +kernel
  change at14 z L s = _
  rw [at14,dite_eq_left hs,ite_eq_left (by decide : subsetDegree s = 14)]
  change (selectedNodeMinor z e).det *
    (exponentFactorialWeight e * (selectedNodeMinor L e).det) = _
  rw [nodes,nodes,weight]
  ring

private theorem term02345 (z L : Fin 5 → F) :
    at14 z L {0,2,3,4,5} =
      (288 : F)⁻¹*((mono5 z ![0,2,3,4,5]).det*(mono5 L ![0,2,3,4,5]).det*(120 : F)⁻¹) := by
  let s : Finset (Fin 9) := {0,2,3,4,5}
  let hs : s.card = 5 := by decide
  let e := (s.orderEmbOfFin hs).toEmbedding
  let f : Fin 5 → Fin 9 := ![0,2,3,4,5]
  have hf : f = s.orderEmbOfFin hs :=
    Finset.orderEmbOfFin_unique hs (by intro j; fin_cases j <;> decide +kernel)
      (by intro a b; fin_cases a <;> fin_cases b <;> decide +kernel)
  have he (j : Fin 5) : e j = f j := (congrFun hf j).symm
  have nodes (v : Fin 5 → F) : selectedNodeMinor v e = mono5 v ![0,2,3,4,5] := by
    ext i j
    have read : (e j).val = (![0,2,3,4,5] : Fin 5 → ℕ) j := by
      rw [he]
      fin_cases j <;> decide +kernel
    simp [selectedNodeMinor,mono5,read]
  have weight : exponentFactorialWeight e = (288 : F)⁻¹*(120 : F)⁻¹ := by
    simp only [exponentFactorialWeight, he]
    decide +kernel
  change at14 z L s = _
  rw [at14,dite_eq_left hs,ite_eq_left (by decide : subsetDegree s = 14)]
  change (selectedNodeMinor z e).det *
    (exponentFactorialWeight e * (selectedNodeMinor L e).det) = _
  rw [nodes,nodes,weight]
  ring

private theorem det_exp8_coeff14_exact_sets (z L : Fin 5 → F) :
    (exp8 z L).det.coeff 14 = ∑ s ∈ fourteenSets, at14 z L s := by
  rw [exp8_factor,rectangular_det_by_sorted_images,Polynomial.finsetSum_coeff]
  simp only [selected_coeff_at14,Finset.sum_coe_sort]
  rw [exponentImages, ← fourteen_gate]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro s hs hout
  have ne : subsetDegree s ≠ 14 := fun e => hout (Finset.mem_filter.mpr ⟨hs,e⟩)
  rw [at14,dite_eq_left (Finset.mem_powersetCard.mp hs).2,ite_eq_right ne]

/-- The exact centered-exponential coefficient extraction, with the absolute
degree of every selected exponent tuple enforced before any node arithmetic. -/
theorem actual_exp8_coeff14_selected (z L : Fin 5 → F) :
    (exp8 z L).det.coeff 14 = (288 : F)⁻¹ * longFourthSelected z L := by
  rw [det_exp8_coeff14_exact_sets,fourteenSets]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,
    term01238, term01247, term01256, term01346, term02345,longFourthSelected]
  ring

/-- The actual centered long-alternant quartic with no extraction hypothesis. -/
theorem actual_centered_long_fourth_coeff {Z : Finset K}
    (z : OmittedFive Z) (hZ : Z.card = 5) (o eps l : K)
    (hs : eps = 1 ∨ eps = -1) (hl : l ∉ level o eps)
    (L : OmittedFive ((level o eps)ᶜ.erase l)) :
    (exp8 z.t L.t).det.coeff 14 =
      ((288 : K)⁻¹*(vand5 z.t).det*(vand5 L.t).det)*(-z.e4*(l-o)^4) :=
  actual_centered_long_fourth_coeff_of_extraction z hZ o eps l hs hl L
    (actual_exp8_coeff14_selected z.t L.t)

end

end RF.CyclicRootRoles.At22.ZeroRepeat
