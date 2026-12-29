module

public import Cyc22EraseFourSites
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

open Cyc22.LengthInterface renaming coeff → raw

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Paley
open scoped BigOperators Classical
open scoped ComplexConjugate
open ThirtyOne.Sound

variable {q : ℂ}

theorem add_raw (hq : IsPrimitiveRoot q 22) (x y j : G) :
    raw q x j * raw q y j = raw q (x+y) j := by
  have chars : ∀ a b : G, (a.val+b.val) % 22 = (a+b).val := by decide
  unfold raw
  rw [pow_mul,pow_mul,pow_mul,← mul_pow,← pow_add,reduce hq (x.val+y.val),chars]

theorem mirror_raw (hq : IsPrimitiveRoot q 22) (T i j : G) :
    raw q (T-i) j = raw q T j * conj (raw q i j) := by
  have root : (raw q i j)^22 = 1 := by
    unfold raw
    rw [← pow_mul,Nat.mul_comm (i.val*j.val) 22,pow_mul,hq.pow_eq_one,one_pow]
  have unit : raw q i j * conj (raw q i j) = 1 := by
    rw [Complex.mul_conj',Complex.norm_eq_one_of_pow_eq_one root (by decide)]
    simp
  calc
    _ = raw q (T-i) j * (raw q i j * conj (raw q i j)) := by rw [unit,mul_one]
    _ = _ := by rw [← mul_assoc,add_raw hq,sub_add_cancel]

/-- A reflected linear coordinate, not a conjugated second Fourier matrix. -/
theorem mirror_pairing (hq : IsPrimitiveRoot q 22) (T : G) (h w : G → ℂ) :
    (∑ i : G, conj (h i) * atRow q w (T-i)) =
      ∑ j : G, w j * raw q T j * conj (atRow q h j) := by
  unfold atRow
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [map_mul,raw_comm q j i,mirror_raw hq]
  ring

/-- The only surviving term is the selected coordinate whose reflected mate
lies outside the original mask. No dimension bound is needed. -/
theorem point_product (hq : IsPrimitiveRoot q 22) {A V : Finset G} {T i₀ : G}
    (stable : ∀ i ∈ A, i ≠ i₀ → T-i ∈ A)
    (h w : G → ℂ) (ha : ∀ i, i ∉ A → h i = 0) (wv : ∀ j, j ∉ V → w j = 0)
    (left : ∀ j ∈ V, atRow q h j = 0) (right : ∀ i ∈ A, atRow q w i = 0) :
    conj (h i₀) * atRow q w (T-i₀) = 0 := by
  calc
    _ = ∑ i : G, conj (h i) * atRow q w (T-i) := by
      symm
      refine Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ _) ?_
      intro i _ other
      by_cases inside : i ∈ A
      · rw [right _ (stable i inside other),mul_zero]
      · rw [ha _ inside,map_zero,zero_mul]
    _ = ∑ j : G, w j * raw q T j * conj (atRow q h j) := mirror_pairing hq T h w
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      by_cases inside : j ∈ V
      · rw [left _ inside,map_zero,mul_zero]
      · rw [wv _ inside,zero_mul,zero_mul]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Paley
end
