module

import Cyc22EraseFourSites
public import Cyc22EraseDihedralRows

public section

open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound
  renaming raw_comm → symmetric

open scoped BigOperators

/- Same-q signed transport on the actual ordered A,V addresses. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Dihedral
open scoped Classical
open RadialBlock

variable {q : ℂ} {A V : Finset G} {h w z y : G → ℂ}

theorem cross (q : ℂ) (z y : G → ℂ) :
    (∑ i, wave q z i * y i) = ∑ j, z j * wave q y j := by
  simp only [wave,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [symmetric q i j]
  ring

theorem slot {x y : ℂ} (h : x * y = 1) (z : ℂ) : y * z = z / x := by
  have n : x ≠ 0 := by
    intro e
    rw [e,zero_mul] at h
    exact zero_ne_one h
  apply (eq_div_iff n).mpr
  calc
    y * z * x = (x * y) * z := by ring
    _ = z := by rw [h,one_mul]

theorem heavy_sum (one : Heavy q A V h z) (y : G → ℂ) :
    (∑ i ∈ A, wave q z i * y i) = ∑ i ∈ A, y i / h i := by
  apply Finset.sum_congr rfl
  intro i hi
  exact slot (one.1 i hi) _

theorem outside_sum (one : Heavy q A V h z) (y : G → ℂ) :
    (∑ j ∈ Vᶜ, z j * wave q y j) = ∑ j ∈ Vᶜ, wave q y j / wave q h j := by
  apply Finset.sum_congr rfl
  intro j hj
  exact slot (one.2 j hj) _

theorem split_axes (S : Finset G) (u : G → ℂ) :
    (∑ i, u i) = (∑ i ∈ S, u i) + ∑ i ∈ Sᶜ, u i :=
  (Finset.sum_add_sum_compl S u).symm

theorem dual_value (one : Heavy q A V h z) (two : Heavy q V A w y) :
    Pin.value q A V w z = Pin.value q V A h y := by
  have eq := cross q z y
  rw [split_axes A (fun i => wave q z i * y i),split_axes V (fun j => z j * wave q y j),
    heavy_sum one y,outside_sum one y] at eq
  have L : (∑ i ∈ Aᶜ, wave q z i * y i) = ∑ i ∈ Aᶜ, wave q z i / wave q w i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_comm]
    exact slot (two.2 i hi) _
  have R : (∑ j ∈ V, z j * wave q y j) = ∑ j ∈ V, z j / w j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [mul_comm]
    exact slot (two.1 j hj) _
  rw [L,R] at eq
  unfold Pin.value
  rw [eq_sub_of_add_eq eq.symm]
  ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Dihedral
end
