module

public import Cyc22BandSevenMajorityFiveHinge
public import Cyc22BandEight64NoHoleUnequalDictionary

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open scoped BandEight

local notation "F₁₁" => ZMod 11

noncomputable section

open BandEight.NoHole64 (evenDict shifted shifted_card shifted_mem shifted_injective)

/-- Literal orders of the existing centered four-sets. -/
@[expose] def fourTuple : Fin 30 → Fin 4 → ℕ :=
  ![![0,1,2,8],![0,1,3,7],![0,1,4,6],![0,2,3,6],![0,2,4,5],
    ![0,3,9,10],![0,4,8,10],![0,5,7,10],![0,5,8,9],![0,6,7,9],
    ![1,2,3,5],![1,2,9,10],![1,3,8,10],![1,4,7,10],![1,4,8,9],
    ![1,5,6,10],![1,5,7,9],![1,6,7,8],![2,3,7,10],![2,3,8,9],
    ![2,4,6,10],![2,4,7,9],![2,5,6,9],![2,5,7,8],![3,4,5,10],
    ![3,4,6,9],![3,4,7,8],![3,5,6,8],![4,5,6,7],![6,8,9,10]]

/-- The second fifteen triples translate the first fifteen by four,
adding one to the sum; no lexicographic reindexing is implicit. -/
@[expose] def threeTuple : Fin 30 → Fin 3 → ℕ :=
  ![![0,1,10],![0,2,9],![0,3,8],![0,4,7],![0,5,6],
    ![1,2,8],![1,3,7],![1,4,6],![2,3,6],![2,4,5],
    ![3,9,10],![4,8,10],![5,7,10],![5,8,9],![6,7,9],
    ![3,4,5],![2,4,6],![1,4,7],![0,4,8],![4,9,10],
    ![1,5,6],![0,5,7],![5,8,10],![6,7,10],![6,8,9],
    ![2,3,7],![1,3,8],![0,3,9],![1,2,9],![0,2,10]]

/-- Set of residues in a listed three-element tuple. -/
@[expose] def shortDict (j : Fin 30) : Finset F₁₁ :=
  Finset.univ.image (fun r => (threeTuple j r : F₁₁))

/-- Column sequence concatenating a four-tuple and a three-tuple. -/
@[expose] def originalColumn (i j : Fin 30) : Fin 7 → ℕ :=
  fun l => Fin.addCases (m := 4) (n := 3) (fourTuple i) (threeTuple j) l

theorem original_pos (i j : Fin 30) : posKeys (originalColumn i j) = evenDict i := by
  simp only [posKeys,originalColumn,Fin.addCases_left]
  fin_cases i <;> decide

theorem original_neg (i j : Fin 30) : negKeys (originalColumn i j) = shortDict j := by
  simp only [negKeys,shortDict,originalColumn,Fin.addCases_right]

theorem original_lt (i j : Fin 30) (l : Fin 7) : originalColumn i j l < 11 := by
  have hp : ∀ a : Fin 30, ∀ b, fourTuple a b < 11 := by
    intro a
    fin_cases a <;> decide
  have hn : ∀ a : Fin 30, ∀ b, threeTuple a b < 11 := by
    intro a
    fin_cases a <;> decide
  refine Fin.addCases (m := 4) (n := 3) (fun r => ?_) (fun r => ?_) l
  · rw [originalColumn,Fin.addCases_left]
    exact hp i r
  · rw [originalColumn,Fin.addCases_right]
    exact hn j r

theorem shortDict_size (j : Fin 30) : (shortDict j).card = 3 := by
  fin_cases j <;> decide

private theorem triple_center (i : Fin 15) :
    (∑ x ∈ shortDict (i.castAdd 15),x) = 0 := by fin_cases i <;> decide

private theorem triple_shift (i : Fin 15) :
    shifted 4 (shortDict (i.castAdd 15)) = shortDict (Fin.natAdd 15 i) := by
  fin_cases i <;> decide

private theorem triple_sum (i : Fin 15) (t : F₁₁) :
    (∑ x ∈ shifted t (shortDict (i.castAdd 15)),x) = 3*t := by
  have inj : Function.Injective (fun x : F₁₁ => t+x) := fun _ _ h => add_left_cancel h
  rw [shifted,Finset.sum_image inj.injOn,Finset.sum_add_distrib,Finset.sum_const,
    nsmul_eq_mul,shortDict_size,triple_center,add_zero,Nat.cast_ofNat]

private theorem triple_inj :
    Function.Injective (fun u : Fin 15 × F₁₁ => shifted u.2 (shortDict (u.1.castAdd 15))) := by
  rintro ⟨i,t⟩ ⟨j,v⟩ h
  change shifted t (shortDict (i.castAdd 15)) = shifted v (shortDict (j.castAdd 15)) at h
  have eq := triple_sum i t
  rw [h,triple_sum] at eq
  have e : v = t := mul_left_cancel₀ (by decide : (3 : F₁₁) ≠ 0) eq
  subst v
  have test : ∀ a b : Fin 15,
      shortDict (a.castAdd 15) = shortDict (b.castAdd 15) → a = b := by
    intro a
    fin_cases a <;> decide
  exact Prod.ext (test i j (shifted_injective t h)) rfl

theorem triple_cover {N : Finset F₁₁} (hN : N.card = 3)
    (sum : (∑ x ∈ N,x) = 0 ∨ (∑ x ∈ N,x) = 1) :
    ∃ j, shortDict j = N := by
  let f := fun u : Fin 15 × F₁₁ => shifted u.2 (shortDict (u.1.castAdd 15))
  have all : Finset.univ.image f = Finset.powersetCard 3 Finset.univ := by
    apply Finset.eq_of_subset_of_card_le
    · intro S h
      obtain ⟨⟨i,t⟩,_,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        (shifted_card t _).trans (shortDict_size (i.castAdd 15))⟩
    · rw [Finset.card_image_of_injective _ triple_inj,Finset.card_powersetCard,
        Finset.card_univ,Finset.card_univ,ZMod.card,Fintype.card_prod,Fintype.card_fin,ZMod.card]
      decide
  have mem : N ∈ Finset.univ.image f := by
    rw [all]
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hN⟩
  obtain ⟨⟨i,t⟩,_,e⟩ := Finset.mem_image.mp mem
  change shifted t (shortDict (i.castAdd 15)) = N at e
  rw [← e,triple_sum] at sum
  rcases sum with h | h
  · have z := (mul_eq_zero.mp h).resolve_left (by decide : (3 : F₁₁) ≠ 0)
    refine ⟨i.castAdd 15,?_⟩
    rw [← e,z]
    ext y
    rw [shifted_mem,sub_zero]
  · have x : t = 4 := mul_left_cancel₀ (by decide : (3 : F₁₁) ≠ 0)
      (h.trans (by decide : (1 : F₁₁) = 3*4))
    exact ⟨Fin.natAdd 15 i,by rw [← e,x,triple_shift]⟩

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
