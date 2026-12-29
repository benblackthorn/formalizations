module

public import Cyc22ZeroRepeatExpGrouping
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Fin
public import Cyc22ZeroRepeatShiftedCorrection

set_option autoImplicit false

public section

noncomputable section

namespace RF.CyclicRootRoles.At22.ZeroRepeat

open Matrix Polynomial
open scoped BigOperators

private theorem four_exponent_degree (k : Fin 4 → Fin 11) (hi : Function.Injective k) :
    6 ≤ ∑ j, (k j).val := by
  have ne (i j : Fin 4) (h : i ≠ j) : (k i).val ≠ (k j).val :=
    fun e => h (hi (Fin.ext e))
  have h01 := ne 0 1 (by decide)
  have h02 := ne 0 2 (by decide)
  have h03 := ne 0 3 (by decide)
  have h12 := ne 1 2 (by decide)
  have h13 := ne 1 3 (by decide)
  have h23 := ne 2 3 (by decide)
  rw [Fin.sum_univ_four]
  omega

/-- Four-by-eleven array of polynomial powers indexed by site products. -/
@[expose] def fourPowerBank {R : Type*} [CommRing R]
    (S : R[X]) (z : Fin 4 → Fin 11) : Matrix (Fin 4) (Fin 11) R[X] :=
  fun i v => S^((z i).val*v.val)

private def shiftedBinomialLeft {R : Type*} [CommRing R]
    (S : R[X]) (z : Fin 4 → Fin 11) : Matrix (Fin 4) (Fin 11) R[X] :=
  fun i d => (S^(z i).val-1)^d.val

private def shiftedBinomialRight {R : Type*} [CommRing R] :
    Matrix (Fin 11) (Fin 11) R[X] :=
  fun d v => ((v.val.choose d.val : ℕ) : R[X])

private theorem shifted_four_factor {R : Type*} [CommRing R] (S : R[X]) (z : Fin 4 → Fin 11) :
    fourPowerBank S z = shiftedBinomialLeft S z * shiftedBinomialRight := by
  apply Matrix.ext
  intro i v
  rw [Matrix.mul_apply]
  change S^((z i).val*v.val) =
    ∑ d : Fin 11, (S^(z i).val-1)^d.val * ((v.val.choose d.val : ℕ) : R[X])
  rw [pow_mul, Fin.sum_univ_eq_sum_range (fun d =>
    (S^(z i).val-1)^d * ((v.val.choose d : ℕ) : R[X]))]
  let u := S^(z i).val-1
  change (S^(z i).val)^v.val = ∑ d ∈ Finset.range 11, u^d * ((v.val.choose d : ℕ) : R[X])
  calc
    _ = (u+1)^v.val := by dsimp [u]; rw [sub_add_cancel]
    _ = ∑ d ∈ Finset.range (v.val+1),u^d*((v.val.choose d : ℕ) : R[X]) := by
      rw [add_pow]
      simp only [one_pow,mul_one]
    _ = _ := by
      apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt v.isLt))
      intro d _ hn
      have bad : v.val < d := by
        have hb : ¬ d < v.val+1 := fun h => hn (Finset.mem_range.mpr h)
        omega
      rw [Nat.choose_eq_zero_of_lt bad,Nat.cast_zero,mul_zero]

private theorem shifted_left_selected_order {R : Type*} [CommRing R]
    (S : R[X]) (hS : S.eval 0 = 1) (z : Fin 4 → Fin 11)
    (k : Fin 4 → Fin 11) (hk : Function.Injective k) :
    (X : R[X])^6 ∣ ((shiftedBinomialLeft S z).submatrix id k).det := by
  classical
  have one (i : Fin 4) : X ∣ S^(z i).val-1 := by
    rw [Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero]
    simp [hS]
  choose D hD using one
  let A : Matrix (Fin 4) (Fin 4) R[X] := fun i j => (D i)^(k j).val
  have h :
      (shiftedBinomialLeft S z).submatrix id k =
        A * Matrix.diagonal (fun j => X^(k j).val) := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_diagonal]
    change (S^(z i).val-1)^(k j).val = (D i)^(k j).val * X^(k j).val
    rw [hD i,mul_pow,mul_comm]
  rw [h,Matrix.det_mul,Matrix.det_diagonal,Finset.prod_pow_eq_pow_sum]
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (four_exponent_degree k hk)) _

/-- Any four selected power columns have at least order six after S(0)=1.
Tags are the actual selected columns; no division or nonsingularity is used. -/
theorem actual_four_power_minor_order {R : Type*} [CommRing R]
    (S : R[X]) (hS : S.eval 0 = 1) (z : Fin 4 → Fin 11) (v : Fin 4 → Fin 11) :
    (X : R[X])^6 ∣ ((fourPowerBank S z).submatrix id v).det := by
  rw [shifted_four_factor]
  have product :
      (shiftedBinomialLeft S z * shiftedBinomialRight).submatrix id v =
        shiftedBinomialLeft S z * (shiftedBinomialRight.submatrix id v) := by
    apply Matrix.ext
    intro i j
    rfl
  rw [product,rectangular_det_expand]
  apply Finset.dvd_sum
  intro k hk
  by_cases hi : Function.Injective k
  · exact dvd_mul_of_dvd_left (shifted_left_selected_order S hS z k hi) _
  · rw [det_duplicate_choice _ hi,zero_mul]
    exact dvd_zero _

/-- In the true cofactor a deleted row leaves these four original row keys.
The last column is still tagged as the other minority, not an H column. -/
@[expose] def actualFourCofactor {R : Type*} [CommRing R] (S : R[X])
    (z : Fin 4 → Fin 11) (H : Fin 3 → Fin 11) (N : Finset (Fin 11)) (y : Fin 11) :
    Matrix (Fin 4) (Fin 4) R[X] :=
  fun i j => Fin.lastCases
    (∑ v ∈ N, 2 * S^(100-y.val*v.val) * S^((z i).val*v.val))
    (fun t => S^((z i).val*(H t).val)) j

/-- Factor the actual remaining main column as its original combination of
power columns. Size four and the signed tags are not weakened or reselected. -/
theorem actual_four_cofactor_order {R : Type*} [CommRing R]
    (S : R[X]) (hS : S.eval 0 = 1)
    (z : Fin 4 → Fin 11) (H : Fin 3 → Fin 11) (N : Finset (Fin 11)) (y : Fin 11) :
    (X : R[X])^6 ∣ (actualFourCofactor S z H N y).det := by
  let W : Matrix (Fin 11) (Fin 4) R[X] := fun v j =>
    Fin.lastCases (if v ∈ N then 2*S^(100-y.val*v.val) else 0)
      (fun t => if v=H t then 1 else 0) j
  have prod : actualFourCofactor S z H N y = fourPowerBank S z * W := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply]
    refine Fin.lastCases ?_ (fun c => ?_) j
    · simp only [actualFourCofactor,W,Fin.lastCases_last,fourPowerBank]
      have trim :
          (∑ v ∈ N, S^((z i).val*v.val) * (if v ∈ N then 2*S^(100-y.val*v.val) else 0)) =
          ∑ v : Fin 11, S^((z i).val*v.val) * (if v ∈ N then 2*S^(100-y.val*v.val) else 0) :=
        Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => by rw [ite_eq_right hv,mul_zero])
      rw [← trim]
      exact Finset.sum_congr rfl fun v hv => by rw [ite_eq_left hv]; ac_rfl
    · simp only [actualFourCofactor,W,Fin.lastCases_castSucc,fourPowerBank]
      rw [Finset.sum_eq_single (H c)]
      · simp
      · intro v _ ne
        simp [ne]
      · intro bad
        exact (bad (Finset.mem_univ _)).elim
  rw [prod,rectangular_det_injective]
  apply Finset.dvd_sum
  intro k _
  exact dvd_mul_of_dvd_left (actual_four_power_minor_order S hS z k) _

/-- Original main columns in their actual H,H,H,Y₀,Y₁ order after substituting S. -/
@[expose] def actualFiveMainColumns {R : Type*} [CommRing R] (S : R[X])
    (z : Fin 5 → Fin 11) (H : Fin 3 → Fin 11) (N : Finset (Fin 11)) (y0 y1 : Fin 11) :
    Matrix (Fin 5) (Fin 5) R[X] :=
  fun i j => Fin.lastCases
    (∑ v ∈ N, 2*S^(100-y1.val*v.val)*S^((z i).val*v.val))
    (fun c : Fin 4 => Fin.lastCases
      (∑ v ∈ N, 2*S^(100-y0.val*v.val)*S^((z i).val*v.val))
      (fun t : Fin 3 => S^((z i).val*(H t).val)) c) j

theorem exact_cofactor_omit_first_minority {R : Type*} [CommRing R] (S : R[X])
    (z : Fin 5 → Fin 11) (H : Fin 3 → Fin 11) (N : Finset (Fin 11)) (y0 y1 : Fin 11)
    (i : Fin 5) :
    (actualFiveMainColumns S z H N y0 y1).submatrix i.succAbove (3 : Fin 5).succAbove =
      actualFourCofactor S (z ∘ i.succAbove) H N y1 := by
  ext a j
  fin_cases j <;> rfl

theorem exact_cofactor_omit_second_minority {R : Type*} [CommRing R] (S : R[X])
    (z : Fin 5 → Fin 11) (H : Fin 3 → Fin 11) (N : Finset (Fin 11)) (y0 y1 : Fin 11)
    (i : Fin 5) :
    (actualFiveMainColumns S z H N y0 y1).submatrix i.succAbove (4 : Fin 5).succAbove =
      actualFourCofactor S (z ∘ i.succAbove) H N y0 := by
  ext a j
  fin_cases j <;> rfl

/-- Exact one-correction valuation for either actual tagged minority column,
including a missing physical overlap. No arbitrary cofactor premise remains. -/
theorem actual_tagged_one_correction_order {R : Type*} [CommRing R]
    (S : R[X]) (hS : S.eval 0 = 1) (z : Fin 5 → Fin 11) (hz : Function.Injective z)
    (H : Fin 3 → Fin 11) (N : Finset (Fin 11)) (y0 y1 : Fin 11)
    (b : Bool) (clear : ℕ) :
    let j : Fin 5 := if b then 4 else 3
    let y := if b then y1 else y0
    (X : R[X])^16 ∣ (oneCorrectionColumn (actualFiveMainColumns S z H N y0 y1)
      z y j (shiftedCorrection S clear)).det := by
  classical
  dsimp only
  let j : Fin 5 := if b then 4 else 3
  let y := if b then y1 else y0
  by_cases hit : ∃ i, z i = y
  · obtain ⟨i,hi⟩ := hit
    apply one_shifted_correction_order _ z hz y i j hi S hS clear
    cases b
    · rw [show j = 3 from rfl,exact_cofactor_omit_first_minority]
      exact actual_four_cofactor_order S hS _ H N y1
    · rw [show j = 4 from rfl,exact_cofactor_omit_second_minority]
      exact actual_four_cofactor_order S hS _ H N y0
  · rw [one_correction_absent (actualFiveMainColumns S z H N y0 y1) z y j _ (fun i h => hit ⟨i,h⟩)]
    exact dvd_zero _

end RF.CyclicRootRoles.At22.ZeroRepeat

end

end
