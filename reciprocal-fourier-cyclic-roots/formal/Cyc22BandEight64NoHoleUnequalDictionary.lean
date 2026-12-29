module

public import Cyc22BandEight64NoHoleUnequalQuartics
public import Cyc22BandEight64NoHoleColumnFamily
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Powerset

public section

set_option autoImplicit false

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64

noncomputable section

local notation "F₁₁" => ZMod 11

/-- All centered four-subsets, with membership and completeness
proved below rather than imported as a census premise. -/
@[expose] def evenDict : Fin 30 → Finset F₁₁ :=
  ![{0,1,2,8},
    {0,1,3,7},
    {0,1,4,6},
    {0,2,3,6},
    {0,2,4,5},
    {0,3,9,10},
    {0,4,8,10},
    {0,5,7,10},
    {0,5,8,9},
    {0,6,7,9},
    {1,2,3,5},
    {1,2,9,10},
    {1,3,8,10},
    {1,4,7,10},
    {1,4,8,9},
    {1,5,6,10},
    {1,5,7,9},
    {1,6,7,8},
    {2,3,7,10},
    {2,3,8,9},
    {2,4,6,10},
    {2,4,7,9},
    {2,5,6,9},
    {2,5,7,8},
    {3,4,5,10},
    {3,4,6,9},
    {3,4,7,8},
    {3,5,6,8},
    {4,5,6,7},
    {6,8,9,10}]

/-- Adding 3 to a four-subset adds one to the sum in F₁₁. -/
@[expose] def oddDict (j : Fin 30) : Finset F₁₁ := shifted 3 (evenDict j)

/-- Coefficient pairs for the even side of the unequal-sum table. -/
@[expose] def evenCoeffs : Fin 30 → F₁₁ × F₁₁ :=
  ![(4,6),(9,1),(1,9),(3,8),(5,4),(4,5),(9,10),(1,2),(3,3),(5,7),(8,5),(6,0),(1,0),(5,0),(7,1),
      (7,0),(10,4),(2,2),(7,10),(9,0),(10,7),(2,0),(4,0),(6,8),(2,9),(6,3),(8,0),(10,0),(3,0),
      (8,6)]

/-- Coefficient pairs for the odd side of the unequal-sum table. -/
@[expose] def oddCoeffs : Fin 30 → F₁₁ × F₁₁ :=
  ![(3,6),(8,4),(0,5),(2,3),(4,9),(3,5),(8,2),(0,9),(2,9),(4,1),(7,3),(5,10),(0,7),(4,5),(6,5),
      (6,4),(9,1),(1,3),(6,3),(8,3),(9,4),(1,1),(3,0),(5,7),(1,10),(5,2),(7,9),(9,8),(2,6),(7,4)]

theorem evenDict_valid (i : Fin 30) :
    (evenDict i).card = 4 ∧ (∑ x ∈ evenDict i,x) = 0 := by
  fin_cases i <;> decide

theorem evenDict_coeff (i : Fin 30) :
    (quadraticRead (evenDict i),linearRead (evenDict i)) = evenCoeffs i := by
  fin_cases i <;> decide

theorem oddDict_coeff (i : Fin 30) :
    (quadraticRead (oddDict i),linearRead (oddDict i)) = oddCoeffs i := by
  fin_cases i <;> decide

private theorem evenCoeffs_injective : Function.Injective evenCoeffs := by
  have h : ∀ i j : Fin 30, evenCoeffs i = evenCoeffs j → i = j := by
    intro i
    fin_cases i <;> decide
  exact fun i j => h i j

theorem evenDict_injective : Function.Injective evenDict := by
  intro i j h
  apply evenCoeffs_injective
  rw [← evenDict_coeff,← evenDict_coeff,h]

theorem evenDict_move (i : Fin 30) (x : F₁₁) :
    (∑ y ∈ shifted x (evenDict i),y) = 4*x := by
  have hi : Function.Injective (fun y : F₁₁ => x+y) := fun _ _ h => add_left_cancel h
  rw [shifted,Finset.sum_image hi.injOn,Finset.sum_add_distrib,Finset.sum_const,
    nsmul_eq_mul,(evenDict_valid i).1,(evenDict_valid i).2,add_zero,Nat.cast_ofNat]

private theorem orbit_inj :
    Function.Injective (fun u : Fin 30 × F₁₁ => shifted u.2 (evenDict u.1)) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  change shifted x (evenDict i) = shifted y (evenDict j) at h
  have he := evenDict_move i x
  rw [h,evenDict_move] at he
  have yx : y = x := mul_left_cancel₀ (by decide : (4 : F₁₁) ≠ 0) he
  subst y
  have ij := evenDict_injective (shifted_injective _ h)
  rw [ij]

/-- An injection of 30 × 11 labelled translates into the 330 four-sets
is onto. No test over the powerset of F₁₁ is needed. -/
theorem quartet_orbit {S : Finset F₁₁} (hc : S.card = 4) :
    ∃ i : Fin 30, ∃ x : F₁₁, shifted x (evenDict i) = S := by
  let f := fun u : Fin 30 × F₁₁ => shifted u.2 (evenDict u.1)
  have all : Finset.univ.image f = Finset.powersetCard 4 Finset.univ := by
    apply Finset.eq_of_subset_of_card_le
    · intro T h
      obtain ⟨⟨i,x⟩,_,rfl⟩ := Finset.mem_image.mp h
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,?_⟩
      exact (shifted_card x _).trans (evenDict_valid i).1
    · rw [Finset.card_image_of_injective _ orbit_inj,Finset.card_powersetCard,
        Finset.card_univ,Finset.card_univ,ZMod.card,Fintype.card_prod,Fintype.card_fin,ZMod.card]
      decide
  have mem : S ∈ Finset.univ.image f := by
    rw [all]
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hc⟩
  obtain ⟨⟨i,x⟩,_,h⟩ := Finset.mem_image.mp mem
  exact ⟨i,x,h⟩

theorem evenDict_covers {S : Finset F₁₁} (hc : S.card = 4)
    (hs : (∑ x ∈ S,x) = 0) : ∃ i, evenDict i = S := by
  obtain ⟨i,x,rfl⟩ := quartet_orbit hc
  rw [evenDict_move] at hs
  have hx := (mul_eq_zero.mp hs).resolve_left (by decide)
  refine ⟨i,?_⟩
  ext y
  rw [shifted_mem,hx,sub_zero]

theorem oddDict_covers {S : Finset F₁₁} (hc : S.card = 4)
    (hs : (∑ x ∈ S,x) = 1) : ∃ i, oddDict i = S := by
  obtain ⟨i,x,rfl⟩ := quartet_orbit hc
  rw [evenDict_move] at hs
  have hx : x = 3 := mul_left_cancel₀ (by decide : (4 : F₁₁) ≠ 0)
    (hs.trans (by decide : (1 : F₁₁) = 4*3))
  exact ⟨i,by rw [hx]; rfl⟩

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
