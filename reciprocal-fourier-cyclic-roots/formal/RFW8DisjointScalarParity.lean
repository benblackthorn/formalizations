module

public import RFW8QuartetOddBank
import Mathlib.Data.Fin.VecNotation

public section

noncomputable section
namespace RF.Central11.CoefficientSaturation

open scoped BigOperators
local notation "W8Key" => ZMod 11

/-- The eight already established centered row shapes of the actual
disjoint-row chart, in the actual normalized-universe order. -/
@[expose] def w8DisjointRow (k : Fin 8) : Finset W8Key :=
  (![ {0,1,2,9,10}, {0,1,3,8,10}, {0,1,4,7,10}, {0,1,5,6,10},
    {1,2,3,6,10}, {1,2,4,5,10}, {1,5,8,9,10}, {1,6,7,9,10} ] :
      Fin 8 → Finset W8Key) k

/-- Eight positive-side tags in the disjoint case. -/
@[expose] def w8DisjointPlusTag (k : Fin 8) : Fin 4 := ![3,2,3,1,2,0,1,3] k
/-- Eight negative-side tags in the disjoint case. -/
@[expose] def w8DisjointMinusTag (k : Fin 8) : Fin 4 := ![3,2,3,1,1,3,2,0] k
/-- Positive-side scale factors for the eight disjoint cases. -/
@[expose] def w8DisjointPlusScale (k : Fin 8) : W8Key := ![10,5,4,2,9,1,5,3] k
/-- Negative-side scale factors for the eight disjoint cases. -/
@[expose] def w8DisjointMinusScale (k : Fin 8) : W8Key := ![1,6,7,2,5,8,2,1] k

theorem w8_disjoint_row_codes (k : Fin 8) :
    w8DisjointPlusScale k ≠ 0 ∧ w8DisjointMinusScale k ≠ 0 ∧
    (Finset.univ.image (fun i : Fin 4 =>
      w8DisjointPlusScale k*fixedLabel (w8DisjointPlusTag k) i+3)) =
        (w8DisjointRow k).erase (-1) ∧
    (Finset.univ.image (fun i : Fin 4 =>
      w8DisjointMinusScale k*fixedLabel (w8DisjointMinusTag k) i+8)) =
        (w8DisjointRow k).erase 1 := by
  fin_cases k <;> decide

/-- Relative scalar phase gates on the ten fixed four-point coefficient
banks. No determinant, physical mask, or rank is evaluated by these gates. -/
theorem w8_disjoint_parity_shapes (k : Fin 8) (u : Fin 4) (c : W8Key)
    (he : ∀ x : W8Key,
      (fixedVector (w8DisjointPlusTag k) u
        ((x-c)*(w8DisjointPlusScale k)⁻¹))%2 =
      (fixedVector (w8DisjointMinusTag k) u
        ((x+c)*(w8DisjointMinusScale k)⁻¹))%2) :
    k.val < 4 ∧ c=0 ∧ (u.val<2 ∨ k=3) := by
  have gate : ∀ (c : W8Key),
      (∀ x : W8Key,
        (fixedVector (w8DisjointPlusTag k) u
          ((x-c)*(w8DisjointPlusScale k)⁻¹))%2 =
        (fixedVector (w8DisjointMinusTag k) u
          ((x+c)*(w8DisjointMinusScale k)⁻¹))%2) →
      k.val<4 ∧ c=0 ∧ (u.val<2 ∨ k=3) := by
    decide +revert +kernel
  exact gate c he

theorem w8_fixed_labels_sum (t : Fin 4) : (∑ i : Fin 4, fixedLabel t i)=0 := by
  fin_cases t <;> decide

/-- Ordered label equality up to permutation is derived from literal
equality of the four-point image sets. -/
theorem w8_affine_label_order (a b : Fin 4 → W8Key)
    (ha : Function.Injective a) (he : Finset.univ.image a=Finset.univ.image b) :
    ∃ σ : Equiv.Perm (Fin 4),∀ i,a i=b (σ i) := by
  classical
  have reach (i : Fin 4) : ∃ j : Fin 4,b j=a i := by
    have hm : a i ∈ Finset.univ.image b := by
      rw [← he]; exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    obtain ⟨j,_,e⟩ := Finset.mem_image.mp hm
    exact ⟨j,e⟩
  let f : Fin 4 → Fin 4 := fun i => Classical.choose (reach i)
  have rd (i : Fin 4) : b (f i)=a i := Classical.choose_spec (reach i)
  have inj : Function.Injective f := by
    intro i j eq
    apply ha
    rw [← rd i,← rd j,eq]
  exact ⟨Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩,
    fun i => (rd i).symm⟩

/-- The sign of each row/column order is immaterial only modulo two.
The affine phase shift is not discarded. -/
theorem w8_affine_quartet_parity {q : ℂ} (hq : IsPrimitiveRoot q 11)
    (t u : Fin 4) (m n c d : W8Key) (hm : m≠0) (hn : n≠0)
    (σ τ : Equiv.Perm (Fin 4)) (x : W8Key) :
    (minorBank (fun i => m*fixedLabel t (σ i)+c)
      (fun i => n*fixedLabel u (τ i)+d) x)%2 =
      (fixedVector t u ((x-4*c*d)*(m*n)⁻¹))%2 := by
  have sm : (∑ i, m*fixedLabel t (σ i))=0 := by
    rw [← Finset.mul_sum,
      Fintype.sum_equiv σ (fun i => fixedLabel t (σ i)) (fixedLabel t) (fun _ => rfl),
      w8_fixed_labels_sum,mul_zero]
  have sn : (∑ i, n*fixedLabel u (τ i))=0 := by
    rw [← Finset.mul_sum,
      Fintype.sum_equiv τ (fun i => fixedLabel u (τ i)) (fixedLabel u) (fun _ => rfl),
      w8_fixed_labels_sum,mul_zero]
  have bank := congrFun (w8_affine_quartet_bank_read hq t u m n c d hm hn σ τ) x
  simp only [sm,sn,zero_mul,mul_zero,zero_add] at bank
  rw [bank]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with ht | ht <;>
    simp [hs,ht]

end RF.Central11.CoefficientSaturation
end
