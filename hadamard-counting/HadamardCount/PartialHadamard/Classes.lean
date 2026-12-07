/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Statements.Counting
import HadamardCount.PartialHadamard.Core
import HadamardCount.PartialHadamard.Normalize
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.EquivFin

/-!
# Classes of partial Hadamard matrices under signed permutations

Signing and permuting rows and columns maps `𝓗(t, n)` to itself and gives an equivalence
relation on it. `H_eq(t, n)` (`partialHadamardClassCount`) is the number of its classes,
and `H_eq(t, n) ≤ H(t, n) ≤ 2^(t+n) t! n! · H_eq(t, n)`.
-/

public section

namespace HadamardCount.PartialHadamard

open Matrix
open scoped BigOperators Nat

@[simp] theorem signedPermute_apply {t n : ℕ} (A : Matrix (Fin t) (Fin n) ℤ)
    (g : SignedOperations t n) (i : Fin t) (j : Fin n) :
    signedPermute A g i j = extensionSign (g.1 i) * extensionSign (g.2.1 j) *
      A (g.2.2.1 i) (g.2.2.2 j) := rfl

private theorem signs_eq_mul (a b : Bool) :
    extensionSign (a == b) = extensionSign a * extensionSign b := by
  cases a <;> cases b <;> norm_num [extensionSign]

theorem signedPermute_isPartialHadamard {t n : ℕ} {A : Matrix (Fin t) (Fin n) ℤ}
    (hA : IsPartialHadamard t n A) (g : SignedOperations t n) :
    IsPartialHadamard t n (signedPermute A g) := by
  constructor
  · intro i j
    rw [signedPermute_apply]
    rcases extensionSign_isSign (g.1 i) with hr | hr <;>
      rcases extensionSign_isSign (g.2.1 j) with hc | hc <;>
      rcases hA.1 (g.2.2.1 i) (g.2.2.2 j) with h | h <;> norm_num [hr, hc, h]
  · ext i l
    have hGram (i l : Fin t) : (∑ j, A i j * A l j) = if i = l then (n : ℤ) else 0 := by
      have h := congrArg (fun M : Matrix (Fin t) (Fin t) ℤ => M i l) hA.2
      by_cases he : i = l <;> simpa [Matrix.mul_apply, Matrix.one_apply, he] using h
    have hsum : (∑ j, signedPermute A g i j * signedPermute A g l j) =
        (extensionSign (g.1 i) * extensionSign (g.1 l)) *
          ∑ j, A (g.2.2.1 i) j * A (g.2.2.1 l) j := by
      have hh (j : Fin n) : signedPermute A g i j * signedPermute A g l j =
          (extensionSign (g.1 i) * extensionSign (g.1 l)) *
            (A (g.2.2.1 i) (g.2.2.2 j) * A (g.2.2.1 l) (g.2.2.2 j)) := by
        simp only [signedPermute_apply]
        rcases extensionSign_isSign (g.2.1 j) with hc | hc <;> rw [hc] <;> ring
      simp_rw [hh, ← Finset.mul_sum]
      exact congrArg (fun z : ℤ => (extensionSign (g.1 i) * extensionSign (g.1 l)) * z)
        (Equiv.sum_comp g.2.2.2 (fun j => A (g.2.2.1 i) j * A (g.2.2.1 l) j))
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [hsum, hGram]
    by_cases hi : i = l
    · subst l
      simp
    · have hit : g.2.2.1 i ≠ g.2.2.1 l := fun h => hi (g.2.2.1.injective h)
      simp [hi, hit]

private theorem signedPermute_id {t n : ℕ} (A : Matrix (Fin t) (Fin n) ℤ) :
    signedPermute A ⟨fun _ => true, fun _ => true, Equiv.refl _, Equiv.refl _⟩ = A := by
  ext i j
  simp [extensionSign]

private theorem signedPermute_inverse {t n : ℕ} (A : Matrix (Fin t) (Fin n) ℤ)
    (g : SignedOperations t n) :
    signedPermute (signedPermute A g)
      ⟨g.1 ∘ g.2.2.1.symm, g.2.1 ∘ g.2.2.2.symm, g.2.2.1.symm, g.2.2.2.symm⟩ = A := by
  ext i j
  simp only [signedPermute_apply, Function.comp_apply, Equiv.apply_symm_apply]
  rcases extensionSign_isSign (g.1 (g.2.2.1.symm i)) with hr | hr <;>
    rcases extensionSign_isSign (g.2.1 (g.2.2.2.symm j)) with hc | hc <;> simp [hr, hc]

private theorem signedPermute_comp {t n : ℕ} (A : Matrix (Fin t) (Fin n) ℤ)
    (g h : SignedOperations t n) :
    signedPermute (signedPermute A g) h =
      signedPermute A ⟨fun i => h.1 i == g.1 (h.2.2.1 i),
        fun j => h.2.1 j == g.2.1 (h.2.2.2 j),
        h.2.2.1.trans g.2.2.1, h.2.2.2.trans g.2.2.2⟩ := by
  ext i j
  simp only [signedPermute_apply, Equiv.trans_apply]
  have hrow := signs_eq_mul (h.1 i) (g.1 (h.2.2.1 i))
  have hcol := signs_eq_mul (h.2.1 j) (g.2.1 (h.2.2.2 j))
  rw [hrow, hcol]
  ring

private def monomialSetoid (t n : ℕ) : Setoid (PartialHadamardMatrix t n) where
  r := signedPermuteEquivalent
  iseqv := by
    constructor
    · intro A
      exact ⟨⟨fun _ => true, fun _ => true, Equiv.refl _, Equiv.refl _⟩,
        signedPermute_id A.val⟩
    · intro A B h
      obtain ⟨g, hg⟩ := h
      refine ⟨⟨g.1 ∘ g.2.2.1.symm, g.2.1 ∘ g.2.2.2.symm, g.2.2.1.symm,
        g.2.2.2.symm⟩, ?_⟩
      rw [← hg, signedPermute_inverse]
    · intro A B C h₀ h₁
      obtain ⟨g, hg⟩ := h₀
      obtain ⟨h, hh⟩ := h₁
      refine ⟨⟨fun i => h.1 i == g.1 (h.2.2.1 i),
        fun j => h.2.1 j == g.2.1 (h.2.2.2 j), h.2.2.1.trans g.2.2.1,
        h.2.2.2.trans g.2.2.2⟩, ?_⟩
      rw [← signedPermute_comp, hg, hh]

private theorem partialHadamardClassCount_eq_card (t n : ℕ) :
    partialHadamardClassCount t n =
      @Fintype.card (Quotient (monomialSetoid t n)) (Fintype.ofFinite _) :=
  @Nat.card_eq_fintype_card (Quotient (monomialSetoid t n)) (Fintype.ofFinite _)

theorem partialHadamardClassCount_le (t n : ℕ) :
    partialHadamardClassCount t n ≤ partialHadamardCount t n := by
  classical
  let _ : Fintype (Quotient (monomialSetoid t n)) := Fintype.ofFinite _
  have h := Fintype.card_le_of_surjective (Quotient.mk (monomialSetoid t n))
    Quotient.mk_surjective
  simpa [partialHadamardClassCount_eq_card, partialHadamardCount] using h

/-- `H(t, n) ≤ H_eq(t, n) · 2^(t+n) t! n!`: every partial Hadamard matrix is a signed
permutation of the representative of its class. -/
theorem partialHadamardCount_le_group_mul_classes (t n : ℕ) :
    partialHadamardCount t n ≤
      partialHadamardClassCount t n * (2^(t+n) * t.factorial * n.factorial) := by
  classical
  let S := monomialSetoid t n
  let _ : Fintype (Quotient S) := Fintype.ofFinite _
  let map : Quotient S × SignedOperations t n → PartialHadamardMatrix t n := fun p =>
    ⟨signedPermute p.1.out.val p.2,
      mem_partialHadamardMatrices.mpr
        (signedPermute_isPartialHadamard (mem_partialHadamardMatrices.mp p.1.out.property) p.2)⟩
  have hmap : Function.Surjective map := by
    intro A
    let q := Quotient.mk S A
    have hq : S q.out A := Quotient.mk_out A
    obtain ⟨g, hg⟩ := hq
    exact ⟨(q,g), Subtype.ext hg⟩
  have h := Fintype.card_le_of_surjective map hmap
  rw [Fintype.card_prod] at h
  have hG : Fintype.card (SignedOperations t n) = 2^(t+n) * t.factorial * n.factorial := by
    simp [Fintype.card_perm, pow_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [hG] at h
  simpa [partialHadamardCount, partialHadamardClassCount_eq_card, S] using h

end HadamardCount.PartialHadamard
