/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

import HadamardCount.Statements.Counting
public import HadamardCount.Counting.Cyclotomic.GramRepresentation
import HadamardCount.Counting.Cyclotomic.GramTrace
import Mathlib.LinearAlgebra.Matrix.HadamardMatrix

/-!
# Theorem 3.4 with matrix equations in the complex embedding

After a complex embedding of `ℚ(ζ_q)`, the Gram conditions of Theorem 3.4 are matrix
equations: `A A* = G` for the realizations of `G` over `𝒪` (`cyclotomicRealizations`), and
`H H* = n I` for the Butson Hadamard matrices (`butsonHadamardMatrices`), which are Mathlib's
Hadamard matrices with `q`-th roots of unity as entries.
`cyclotomicBound_iff_butsonCyclotomicBound` shows that `ButsonCyclotomicBound`, the statement
of Theorem 3.4, is equivalent to `CyclotomicBound`, its form with the Gram condition computed
in `ℚ(ζ_q)`.
-/

public section

noncomputable section
open scoped BigOperators ComplexConjugate HadamardCount.Counting.Cyclotomic
namespace HadamardCount.Counting
namespace Cyclotomic

theorem hermitian_iff_matrix (q : ℕ) [NeZero q] {t : ℕ} (σ : field q →ₐ[ℚ] ℂ)
    (G : Matrix (Fin t) (Fin t) (O q)) :
    Hermitian q G ↔ (complexEntries q σ G).conjTranspose=complexEntries q σ G := by
  constructor
  · intro h; ext i j
    change conj (σ (inc q (G j i)))=σ (inc q (G i j))
    rw [←embed_bar]; exact congrArg σ (h i j).symm
  · intro h i j
    apply σ.injective
    change σ (inc q (G i j))=σ (bar q (inc q (G j i)))
    rw [embed_bar]
    exact (congrFun (congrFun h i) j).symm

theorem cyclotomicRealizationsInField_eq (q : ℕ) [NeZero q] {t n : ℕ}
    (G : Matrix (Fin t) (Fin t) (O q)) :
    cyclotomicRealizationsInField q (n := n) G = cyclotomicRealizations q (n := n) G := by
  ext A
  exact cyclotomicRealizationsInField_iff_matrix q (complexEmbedding q) G A

/-- For `q > 0`, the Butson Hadamard matrices are Mathlib's Hadamard matrices whose entries
are `q`-th roots of unity. -/
theorem mem_butsonHadamardMatrices_iff {n q : ℕ} (hq : 0 < q)
    (H : Matrix (Fin n) (Fin n) ℂ) :
    H ∈ butsonHadamardMatrices q n ↔ Matrix.IsHadamard H ∧ ∀ i j, H i j ^ q = 1 := by
  constructor
  · rintro ⟨hroot, hgram⟩
    refine ⟨?_, hroot⟩
    cases n with
    | zero =>
      exact ⟨fun i => Fin.elim0 i, Matrix.ext fun i => Fin.elim0 i,
        Matrix.ext fun i => Fin.elim0 i⟩
    | succ n =>
      apply Matrix.IsHadamard.of_mul_conjTranspose
      · intro i j
        have hnormpow : ‖H i j‖ ^ q = 1 := by
          simpa only [norm_pow, norm_one] using congrArg norm (hroot i j)
        have hnorm := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hq.ne').mp hnormpow
        rw [Unitary.mem_iff_star_mul_self]
        change (starRingEnd ℂ) (H i j) * H i j = 1
        rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hnorm]
        simp
      · simpa only [Fintype.card_fin] using hgram
      · exact IsRegular.of_ne_zero (by rw [Fintype.card_fin]; exact_mod_cast Nat.succ_ne_zero n)
  · rintro ⟨h, hroot⟩
    exact ⟨hroot, by simpa only [Fintype.card_fin] using h.mul_conjTranspose⟩

theorem butsonHadamardMatricesEntrywise_eq (q n : ℕ) :
    butsonHadamardMatricesEntrywise q n = butsonHadamardMatrices q n := by
  ext H; exact butsonHadamardMatricesEntrywise_iff_matrix q H

theorem butsonHadamardMatricesEntrywise_finite (q n : ℕ) [NeZero q] :
    (butsonHadamardMatricesEntrywise q n).Finite :=
  (rootRealizations_bijOn q n (complexEmbedding q)).finite_iff_finite.mp
    ((cyclotomicRealizationsInField_finite q _).subset fun _ h => h.1)

theorem wholeOrder_generated (q : ℕ) [NeZero q] :
    Algebra.adjoin ℤ {IsCyclotomicExtension.zeta q ℤ (O q)} = ⊤ := by
  let η := IsCyclotomicExtension.zeta q ℤ (O q)
  have hη : IsPrimitiveRoot η q := IsCyclotomicExtension.zeta_spec ..
  apply top_unique
  intro x _
  have hle : Algebra.adjoin ℤ {z : O q | z^q=1} ≤ Algebra.adjoin ℤ {η} := by
    apply Algebra.adjoin_le
    intro z hz
    obtain ⟨k,_,hk⟩ := hη.eq_pow_of_pow_eq_one hz
    rw [←hk]; exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton η)) _
  exact hle (((IsCyclotomicExtension.iff_singleton q ℤ (O q)).mp (orderCycl q)).2 x)

/-- The map `ℤ → ℤ[ζ_1]` is bijective. -/
theorem algebraMap_int_O_one_bijective : Function.Bijective (algebraMap ℤ (O 1)) := by
  refine ⟨CyclotomicRing.algebraBase_injective 1 ℤ ℚ,?_⟩
  intro x
  apply Algebra.mem_bot.mp
  rw [IsCyclotomicExtension.singleton_one ℤ (O 1)]
  exact Algebra.mem_top

/-- The map `ℤ → ℤ[ζ_2]` is bijective. -/
theorem algebraMap_int_O_two_bijective : Function.Bijective (algebraMap ℤ (O 2)) := by
  refine ⟨CyclotomicRing.algebraBase_injective 2 ℤ ℚ,?_⟩
  intro x
  have h : Algebra.adjoin ℤ {z : O 2 | z^2=1} ≤ ⊥ := by
    apply Algebra.adjoin_le
    intro z hz
    rcases sq_eq_one_iff.mp hz with he|he
    · rw [he]; exact Subalgebra.one_mem _
    · rw [he]; exact Subalgebra.neg_mem _ (Subalgebra.one_mem _)
  apply Algebra.mem_bot.mp
  exact h (((IsCyclotomicExtension.iff_singleton 2 ℤ (O 2)).mp (orderCycl 2)).2 x)

end Cyclotomic
open _root_.HadamardCount.Counting.Cyclotomic

/-- The two forms of Theorem 3.4 are equivalent. -/
theorem cyclotomicBound_iff_butsonCyclotomicBound : CyclotomicBound ↔ ButsonCyclotomicBound := by
  constructor
  · rintro ⟨hc, hb⟩
    constructor
    · intro q _ K hK
      obtain ⟨C, hC, bound⟩ := hc q K hK
      refine ⟨C, hC, ?_⟩
      intro n t hn ht htn G hG hGE
      rw [← cyclotomicRealizationsInField_eq q G]
      exact bound n t hn ht htn G ((hermitian_iff_matrix q _ G).mpr hG) hGE
    · intro q hq
      obtain ⟨C, hC, bound⟩ := hb q hq
      exact ⟨C, hC, fun n hn => by rw [← butsonHadamardMatricesEntrywise_eq]; exact bound n hn⟩
  · rintro ⟨hc, hb⟩
    constructor
    · intro q hq K hK
      obtain ⟨C, hC, bound⟩ := hc q K hK
      refine ⟨C, hC, ?_⟩
      intro n t hn ht htn G hG hGE
      have h := bound n t hn ht htn G ((hermitian_iff_matrix q _ G).mp hG) hGE
      rw [← cyclotomicRealizationsInField_eq q G] at h
      simpa using h
    · intro q hq
      obtain ⟨C, hC, bound⟩ := hb q hq
      exact ⟨C, hC, fun n hn => by rw [butsonHadamardMatricesEntrywise_eq]; exact bound n hn⟩

end HadamardCount.Counting
