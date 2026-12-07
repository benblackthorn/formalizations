/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Counting.Cyclotomic.GramMatrixForm

/-!
# Butson Hadamard matrices as realizations

A complex embedding, applied entrywise, is a bijection from the realizations of `n I`
over the `q`-th roots of unity in `𝒪` to `BH(n, q)`. For `q = 1` and `n ≥ 2` there
are no Butson Hadamard matrices, and for `q = 2` they are the real Hadamard matrices
of order `n`. All counts are labelled.
-/

public section

noncomputable section
open scoped BigOperators ComplexConjugate HadamardCount.Counting.Cyclotomic
namespace HadamardCount.Counting.Cyclotomic

/-- The Gram matrix `n I` over `𝒪`. -/
@[expose]
def identityGram (q n : ℕ) : Matrix (Fin n) (Fin n) (O q) :=
  fun i k => if i=k then (n:O q) else 0

theorem complexEntries_injective (q : ℕ) (σ : field q →ₐ[ℚ] ℂ) {t n : ℕ} :
    Function.Injective (complexEntries q (t:=t) (n:=n) σ) := by
  intro A B h
  ext i j
  exact (CyclotomicRing.adjoin_algebra_injective q ℤ ℚ)
    (σ.injective (congrFun (congrFun h i) j))

theorem complexEntries_identity (q n : ℕ) (σ : field q →ₐ[ℚ] ℂ) :
    complexEntries q σ (identityGram q n) = (n:ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j
  by_cases hi : i=j <;> simp [complexEntries, identityGram, Matrix.smul_apply, hi]

/-- A complex embedding, applied entrywise, is a bijection from the realizations of `n I`
over the `q`-th roots of unity in `𝒪` to the Butson Hadamard matrices `BH(n, q)`. -/
theorem rootRealizations_bijOn (q n : ℕ) [NeZero q] (σ : field q →ₐ[ℚ] ℂ) :
    Set.BijOn (complexEntries q σ)
      {A ∈ cyclotomicRealizationsInField q (n := n) (identityGram q n) |
        ∀ i j, A i j ∈ rootAlphabet q}
      (butsonHadamardMatricesEntrywise q n) := by
  classical
  refine ⟨?_, (complexEntries_injective q σ).injOn, ?_⟩
  · intro A hA
    have h := (cyclotomicRealizationsInField_iff_matrix q σ _ _).mp hA.1
    apply (butsonHadamardMatricesEntrywise_iff_matrix q _).mpr
    refine ⟨fun i j => (complex_root_iff q σ).2 ⟨A i j, hA.2 i j, rfl⟩, ?_⟩
    exact h.trans (complexEntries_identity q n σ)
  · intro B hB
    have h := (butsonHadamardMatricesEntrywise_iff_matrix q _).mp hB
    have roots (i j : Fin n) := (complex_root_iff q σ).1 (h.1 i j)
    let A : Matrix (Fin n) (Fin n) (O q) := fun i j => (roots i j).choose
    have he : complexEntries q σ A = B := by
      ext i j; exact (roots i j).choose_spec.2
    refine ⟨A, ⟨(cyclotomicRealizationsInField_iff_matrix q σ _ _).mpr ?_,
      fun i j => (roots i j).choose_spec.1⟩, he⟩
    rw [he, complexEntries_identity]; exact h.2

theorem rootRealizations_ncard_eq_complex (q n : ℕ) [NeZero q] (σ : field q →ₐ[ℚ] ℂ) :
    {A ∈ cyclotomicRealizationsInField q (n := n) (identityGram q n) |
      ∀ i j, A i j ∈ rootAlphabet q}.ncard =
      (butsonHadamardMatricesEntrywise q n).ncard :=
  (rootRealizations_bijOn q n σ).ncard_eq

theorem q_one_butson_empty {n : ℕ} (hn : 2≤n) : butsonHadamardMatricesEntrywise 1 n = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro A hA
  have allOne (i j : Fin n) : A i j=1 := by simpa using hA.1 i j
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hij : i≠j := by intro e; have := congrArg Fin.val e; change 0=1 at this; omega
  have hh := hA.2 i j
  have hz : (n:ℂ)=0 := by simpa only [allOne,map_one,mul_one,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,mul_one,ite_eq_right hij] using hh
  have : n=0 := by exact_mod_cast hz
  omega

/-- An integer matrix as a complex matrix. -/
@[expose]
def intMatrixCast {m n : ℕ} (A : ZMat m n) : Matrix (Fin m) (Fin n) ℂ :=
  fun i j => (A i j:ℂ)

theorem intMatrixCast_inj {m n : ℕ} : Function.Injective (@intMatrixCast m n) := by
  intro A B e; ext i j
  have h : (A i j:ℂ)=(B i j:ℂ) := congrFun (congrFun e i) j
  exact_mod_cast h

theorem intMatrixCast_rowGram {m n : ℕ} (A : ZMat m n) :
    intMatrixCast (A*A.transpose)=intMatrixCast A*(intMatrixCast A).conjTranspose := by
  ext i j
  change ((∑ k, A i k*A j k:ℤ):ℂ)=∑ k, (A i k:ℂ)*conj (A j k:ℂ)
  simp

theorem intMatrixCast_identity (n : ℕ) :
    intMatrixCast ((n:ℤ) • (1:ZMat n n))=(n:ℂ) • (1:Matrix (Fin n) (Fin n) ℂ) := by
  ext i j
  by_cases hi : i=j <;> simp [intMatrixCast, Matrix.smul_apply, hi]

theorem q_two_real_bijOn (n : ℕ) :
    Set.BijOn intMatrixCast (signRealizations n n ((n:ℤ) • (1:ZMat n n)))
      (butsonHadamardMatricesEntrywise 2 n) := by
  classical
  refine ⟨?_,intMatrixCast_inj.injOn,?_⟩
  · intro A hA
    apply (butsonHadamardMatricesEntrywise_iff_matrix 2 _).mpr
    refine ⟨fun i j => ?_,?_⟩
    · rcases hA.2 i j with h|h <;> simp [intMatrixCast,h]
    · rw [←intMatrixCast_rowGram,show A*A.transpose = _ from hA.1,intMatrixCast_identity]
  · intro B hB
    have h := (butsonHadamardMatricesEntrywise_iff_matrix 2 _).mp hB
    have pick (i j : Fin n) : ∃ z : ℤ, (z=1 ∨ z= -1) ∧ (z:ℂ)=B i j := by
      rcases sq_eq_one_iff.mp (h.1 i j) with e|e
      · exact ⟨1,Or.inl rfl,by simpa using e.symm⟩
      · exact ⟨-1,Or.inr rfl,by simpa using e.symm⟩
    let A : ZMat n n := fun i j => (pick i j).choose
    have he : intMatrixCast A=B := by ext i j; exact (pick i j).choose_spec.2
    refine ⟨A,⟨?_,fun i j => (pick i j).choose_spec.1⟩,he⟩
    show A*A.transpose = _
    apply intMatrixCast_inj
    rw [intMatrixCast_rowGram,he,intMatrixCast_identity]; exact h.2

theorem q_two_real_ncard (n : ℕ) :
    (butsonHadamardMatricesEntrywise 2 n).ncard =
      (signRealizations n n ((n:ℤ) • (1:ZMat n n))).ncard :=
  (q_two_real_bijOn n).ncard_eq.symm

end HadamardCount.Counting.Cyclotomic
