module

import Cyc22BandEight64NoHoleUnequalAffine
public import Cyc22BandEight64NoHoleRowMount
public import Cyc22BandEight64FullSignedColumns

public section

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

local notation "F₁₁" => ZMod 11

private def eqIndex (i : Fin 6) : Fin 37 := ⟨31+i.val,by omega⟩

private def no_stabilizer (i j : Fin 6) : Prop :=
  ∀ d : F₁₁, d ≠ 0 →
    left (eqIndex i) = mount 0 d (left (eqIndex j)) →
    right (eqIndex i) = mount 0 d (right (eqIndex j)) → d = 1

private instance stab_dec (i j : Fin 6) : Decidable (no_stabilizer i j) := by
  unfold no_stabilizer
  infer_instance

private theorem stab00 (j : Fin 6) : no_stabilizer 0 j := by
  fin_cases j <;> decide
private theorem stab01 (j : Fin 6) : no_stabilizer 1 j := by
  fin_cases j <;> decide
private theorem stab02 (j : Fin 6) : no_stabilizer 2 j := by
  fin_cases j <;> decide
private theorem stab03 (j : Fin 6) : no_stabilizer 3 j := by
  fin_cases j <;> decide
private theorem stab04 (j : Fin 6) : no_stabilizer 4 j := by
  fin_cases j <;> decide
private theorem stab05 (j : Fin 6) : no_stabilizer 5 j := by
  fin_cases j <;> decide

private theorem centered_unique (i j : Fin 6) : no_stabilizer i j := by
  fin_cases i
  · exact stab00 j
  · exact stab01 j
  · exact stab02 j
  · exact stab03 j
  · exact stab04 j
  · exact stab05 j

private theorem centered_index (k : Fin 37) (h : ¬ k.val < 31) :
    ∃ i, eqIndex i = k :=
  ⟨⟨k.val-31,by omega⟩,Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt h))⟩

theorem mount_comp (c d e : F₁₁) (S : Finset F₁₁) :
    mount c d (mount 0 e S) = mount c (d*e) S := by
  unfold mount
  rw [Finset.image_image]
  simp only [Function.comp_def,zero_add,mul_assoc]

theorem mount_inter (c d : F₁₁) (hd : d ≠ 0) (P N : Finset F₁₁) :
    mount c d P ∩ mount c d N = mount c d (P ∩ N) := by
  ext x
  rw [Finset.mem_inter,mount_mem _ _ hd,mount_mem _ _ hd,mount_mem _ _ hd,Finset.mem_inter]

private theorem unit_mount (S : Finset F₁₁) : mount 0 1 S = S := by
  ext x
  rw [mount_mem _ _ (one_ne_zero : (1 : F₁₁) ≠ 0),sub_zero,div_one]

/-- The odd sum fixes a nonzero gap outright. For zero gap the
six literal representatives have disjoint free scalar orbits. -/
theorem unique_scale {i j : Fin 37} {d : F₁₁} (hd : d ≠ 0)
    (p : left i = mount 0 d (left j)) (n : right i = mount 0 d (right j)) :
    i = j ∧ d = 1 := by
  have sum := (columns_valid i).2.2.2.1
  rw [n,mount_sum _ _ hd _ (columns_valid j).2.1,(columns_valid j).2.2.2.1,
    mul_zero,zero_add] at sum
  have unit : d = 1 := by
    by_cases hi : i.val < 31
    · by_cases hj : j.val < 31
      · simpa only [ite_eq_left hi,ite_eq_left hj,mul_one] using sum
      · simp [hi,hj] at sum
    · by_cases hj : j.val < 31
      · exact (hd (by simpa only [ite_eq_left hj,ite_eq_right hi,mul_one] using sum)).elim
      · obtain ⟨a,rfl⟩ := centered_index i hi
        obtain ⟨b,rfl⟩ := centered_index j hj
        exact centered_unique a b d hd p n
  rw [unit,unit_mount] at p n
  exact ⟨shape_injective p n,unit⟩

theorem recover_scales (c d e : F₁₁) (hd : d ≠ 0) (he : e ≠ 0) (i j : Fin 37)
    (p : mount c d (left i) = mount c e (left j))
    (n : mount c d (right i) = mount c e (right j)) :
    i = j ∧ d = e := by
  have ratio (P N : Finset F₁₁) (h : mount c d P = mount c e N) :
      P = mount 0 (e/d) N := by
    apply mount_injective c d hd
    rw [mount_comp,mul_div_cancel₀ _ hd,h]
  obtain ⟨eq,one⟩ := unique_scale (div_ne_zero he hd) (ratio _ _ p) (ratio _ _ n)
  exact ⟨eq,(((div_eq_iff hd).mp one).trans (one_mul d)).symm⟩

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
