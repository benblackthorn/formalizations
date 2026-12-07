/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Statements.Counting
public import HadamardCount.Sharpness.GramCore
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin

/-!
# The block matrices of Proposition 4.1

The Gram `FFᵀ + PG₀Pᵀ` of the matrices `[F | PA]` of Proposition 4.1(1) has rank at most
`b + r`. `exists_sign_block_family` turns a set of sign matrices with Gram `G₀` into as
many square sign matrices with one Gram. For Proposition 4.1(2), padding with zero rows
turns a set of integer matrices with Gram `G₀` into as many realizations of `diag(G₀, 0)`,
with the same rank and trace (`exists_integer_padded_family`).
-/

public section

namespace HadamardCount.Sharpness

open Matrix
open scoped BigOperators

theorem selection_mul {n r k : ℕ} (p : Fin n → Fin r) (A : Matrix (Fin r) (Fin k) ℤ)
    (i : Fin n) (j : Fin k) : (selection p * A) i j = A (p i) j := by
  classical
  rw [Matrix.mul_apply]
  simp [selection, eq_comm, ite_mul]

private theorem surjective_selector {n r : ℕ} (hr : 0 < r) (hrn : r ≤ n) :
    ∃ p : Fin n → Fin r, Function.Surjective p := by
  let p : Fin n → Fin r := fun i => ⟨i.val % r, Nat.mod_lt _ hr⟩
  refine ⟨p, ?_⟩
  intro j
  refine ⟨⟨j.val, j.isLt.trans_le hrn⟩, ?_⟩
  exact Fin.ext (Nat.mod_eq_of_lt j.isLt)

/-- For `n ≤ 2^b` there is an `n × b` sign matrix with distinct rows. -/
theorem exists_signMatrix_injective {n b : ℕ} (hb : n ≤ 2 ^ b) :
    ∃ F : Matrix (Fin n) (Fin b) ℤ, IsSignMatrix n b F ∧ Function.Injective F := by
  classical
  let e : (Fin b → Bool) ≃ Fin (2 ^ b) :=
    (Fintype.equivFin (Fin b → Bool)).trans (finCongr (by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]))
  let bits (i : Fin n) := e.symm (Fin.castLE hb i)
  let F : Matrix (Fin n) (Fin b) ℤ :=
    Matrix.of fun i j => if bits i j then 1 else -1
  refine ⟨F, ?_, ?_⟩
  · intro i j
    change (if bits i j then (1 : ℤ) else -1) = 1 ∨ (if bits i j then (1 : ℤ) else -1) = -1
    split <;> simp
  · intro i j hij
    have hbits : bits i = bits j := by
      funext k
      have hk := congrFun hij k
      change (if bits i k then (1 : ℤ) else -1) = (if bits j k then 1 else -1) at hk
      cases hi : bits i k <;> cases hj : bits j k <;> simp [hi, hj] at hk ⊢
    have h := (e.symm.injective hbits : Fin.castLE hb i = Fin.castLE hb j)
    exact Fin.ext (congrArg (fun x : Fin (2 ^ b) => x.val) h)

/-- Vertical analogue of `hcat`. -/
@[expose]
def vcat {R : Type*} {n b m : ℕ} (F : Matrix (Fin b) (Fin n) R)
    (A : Matrix (Fin m) (Fin n) R) : Matrix (Fin (b + m)) (Fin n) R :=
  Matrix.of (Fin.append (fun i => F i) (fun i => A i))

theorem hcat_mul_vcat {R : Type*} [NonUnitalNonAssocSemiring R] {n b m : ℕ}
    (F : Matrix (Fin n) (Fin b) R) (B : Matrix (Fin n) (Fin m) R)
    (U : Matrix (Fin b) (Fin n) R) (V : Matrix (Fin m) (Fin n) R) :
    hcat F B * vcat U V = F * U + B * V := by
  ext i j
  simp [hcat, vcat, Matrix.mul_apply, Fin.sum_univ_add]

theorem rowGram_hcat {n b m : ℕ}
    (F : Matrix (Fin n) (Fin b) ℤ) (B : Matrix (Fin n) (Fin m) ℤ) :
    rowGram (hcat F B) = rowGram F + rowGram B := by
  ext i j
  simp [rowGram_apply, hcat, Fin.sum_univ_add]

theorem signBlock_gram {n b m r : ℕ} (hcols : b + m = n)
    (F : Matrix (Fin n) (Fin b) ℤ) (p : Fin n → Fin r)
    (A : Matrix (Fin r) (Fin m) ℤ) :
    rowGram (signBlock hcols F p A) = rowGram F + selection p * rowGram A * (selection p)ᵀ := by
  subst n
  have h : signBlock rfl F p A = hcat F (selection p * A) := by
    ext i j; rfl
  rw [h, rowGram_hcat]
  simp only [rowGram, Matrix.transpose_mul, Matrix.mul_assoc]

theorem signBlock_injective {n b m r : ℕ} (hcols : b+m=n)
    (F : Matrix (Fin n) (Fin b) ℤ) {p : Fin n → Fin r} (hp : Function.Surjective p) :
    Function.Injective (signBlock hcols F p) := by
  subst n
  intro A B h
  ext u j
  obtain ⟨i, hi⟩ := hp u
  have h' := congrArg (fun H : Matrix _ _ ℤ => H i (Fin.natAdd b j)) h
  simpa [signBlock, hcat, selection_mul, hi] using h'

theorem signBlock_distinct {n b m r : ℕ} (hcols : b+m=n)
    {F : Matrix (Fin n) (Fin b) ℤ} (hF : Function.Injective F)
    (p : Fin n → Fin r) (A : Matrix (Fin r) (Fin m) ℤ) :
    Function.Injective (signBlock hcols F p A) := by
  subst n
  intro i j h
  apply hF
  funext k
  have h' := congrFun h (Fin.castAdd m k)
  simpa [signBlock, hcat] using h'

theorem intRank_signBlock_gram_le {n b r : ℕ}
    (F : Matrix (Fin n) (Fin b) ℤ) (P : Matrix (Fin n) (Fin r) ℤ)
    (G₀ : Matrix (Fin r) (Fin r) ℤ) :
    intRank (rowGram F + P * G₀ * Pᵀ) ≤ b + r := by
  let U := F.map (Int.castRingHom ℚ)
  let W := P.map (Int.castRingHom ℚ)
  let RG₀ := G₀.map (Int.castRingHom ℚ)
  have e : (rowGram F + P * G₀ * Pᵀ).map (Int.castRingHom ℚ) =
      hcat U W * vcat Uᵀ (RG₀ * Wᵀ) := by
    rw [hcat_mul_vcat]
    change ((F * Fᵀ + P * G₀ * Pᵀ).map (Int.castRingHom ℚ)) = _
    rw [Matrix.map_add _ (map_add (Int.castRingHom ℚ))]
    simp only [Matrix.map_mul, Matrix.transpose_map]
    change U * Uᵀ + W * RG₀ * Wᵀ = U * Uᵀ + W * (RG₀ * Wᵀ)
    rw [Matrix.mul_assoc W RG₀ Wᵀ]
  rw [intRank, e]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

/-- Let `S` be a set of `r × m` sign matrices with Gram `G₀`, `b + m = n`, `n ≤ 2^b` and
`0 < r ≤ n`. Then there are an `n × b` sign matrix `F` with distinct rows and a surjective
`p` such that the matrices `[F | PA]`, `A ∈ S`, are `|S|` distinct sign realizations of
`G = FFᵀ + PG₀Pᵀ`, a matrix of rank at most `b + r`. -/
theorem exists_sign_block_family {n b m r : ℕ} (hcols : b+m=n) (hb : n ≤ 2^b)
    (hr : 0 < r) (hrn : r ≤ n) {G₀ : Matrix (Fin r) (Fin r) ℤ}
    {S : Finset (Matrix (Fin r) (Fin m) ℤ)}
    (hS : ∀ A ∈ S, IsSignMatrix r m A ∧ rowGram A = G₀) :
    ∃ (F : Matrix (Fin n) (Fin b) ℤ) (p : Fin n → Fin r)
      (G : Matrix (Fin n) (Fin n) ℤ) (T : Finset (Matrix (Fin n) (Fin n) ℤ)),
      IsSignMatrix n b F ∧ Function.Injective F ∧ Function.Surjective p ∧
      G = rowGram F + selection p * G₀ * (selection p)ᵀ ∧ intRank G ≤ b+r ∧
      T.card = S.card ∧
      ∀ H ∈ T, rowGram H = G ∧
        ∃ A : Matrix (Fin r) (Fin m) ℤ, IsSignMatrix r m A ∧ H = signBlock hcols F p A := by
  obtain ⟨F,hF,hFi⟩ := exists_signMatrix_injective hb
  obtain ⟨p,hp⟩ := surjective_selector hr hrn
  let T := S.map ⟨signBlock hcols F p, signBlock_injective hcols F hp⟩
  refine ⟨F,p,_,T,hF,hFi,hp,rfl,intRank_signBlock_gram_le F (selection p) G₀,
    Finset.card_map _, ?_⟩
  intro H hH
  obtain ⟨A,hA,rfl⟩ := Finset.mem_map.mp hH
  obtain ⟨hAs,hAg⟩ := hS A hA
  refine ⟨?_, A, hAs, rfl⟩
  change rowGram (signBlock hcols F p A) = _
  rw [signBlock_gram, hAg]

/-- Make an `n × n` matrix from `r` rows. For `r ≤ n`, append zero rows.
For `r > n`, keep the first `n` rows. -/
@[expose]
def padZeroRows {n r : ℕ} (A : Matrix (Fin r) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if h : i.val < r then A ⟨i.val,h⟩ j else 0

theorem padZeroRows_injective {n r : ℕ} (hrn : r ≤ n) :
    Function.Injective (@padZeroRows n r) := by
  intro A B h
  ext i j
  have he := congrArg (fun E : Matrix (Fin n) (Fin n) ℤ => E (Fin.castLE hrn i) j) h
  simpa [padZeroRows, i.isLt] using he

theorem rowGram_padZeroRows {n r : ℕ} (A : Matrix (Fin r) (Fin n) ℤ) :
    rowGram (padZeroRows A) = padGram (rowGram A) := by
  ext i j
  by_cases hi : i.val < r <;> by_cases hj : j.val < r <;>
    simp [rowGram_apply, padZeroRows, padGram, hi, hj]

theorem intRank_rowGram {n r : ℕ} (A : Matrix (Fin r) (Fin n) ℤ) :
    intRank (rowGram A) = intRank A := by
  unfold intRank rowGram
  rw [Matrix.map_mul, Matrix.transpose_map, Matrix.rank_self_mul_transpose]

theorem intRank_padGram {n r : ℕ} (hrn : r ≤ n)
    (G₀ : Matrix (Fin r) (Fin r) ℤ) (hG₀ : intRank G₀ = r) :
    intRank (@padGram n r G₀) = r := by
  let f : Fin r → Fin n := Fin.castLE hrn
  let A := (padGram (n := n) G₀).map (Int.castRingHom ℚ)
  let s := (Finset.univ : Finset (Fin r)).map
    (⟨f, fun i j h => Fin.ext (congrArg (fun x : Fin n => x.val) h)⟩ : Fin r ↪ Fin n)
  have hc : s.card = r := by simp [s]
  have hs : Function.support A.row ⊆ s := by
    intro i hi
    by_cases hr : i.val < r
    · exact Finset.mem_map.mpr ⟨⟨i.val,hr⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · apply (hi ?_).elim
      funext j
      simp [A, Matrix.row, padGram, hr]
  have htop : A.submatrix f f = G₀.map (Int.castRingHom ℚ) := by
    ext i j
    simp [A, padGram, f, i.isLt, j.isLt]
  have hlo : intRank G₀ ≤ A.rank := by
    have h := Matrix.rank_submatrix_le A f f
    rwa [htop] at h
  have hhi : A.rank ≤ r := (Matrix.rank_le_card_of_support_subset A s hs).trans_eq hc
  change A.rank = r
  rw [hG₀] at hlo
  exact le_antisymm hhi hlo

theorem trace_padGram {n r e : ℕ} (hrn : r ≤ n)
    (G₀ : Matrix (Fin r) (Fin r) ℤ) (hG₀ : ∀ i, G₀ i i = (e : ℤ)) :
    (padGram (n := n) G₀).trace = (r : ℤ) * e := by
  have hn : r + (n-r)=n := Nat.add_sub_of_le hrn
  have h1 : (∑ i : Fin n, padGram (n := n) G₀ i i) =
      ∑ i : Fin (r+(n-r)), padGram (n := n) G₀ (Fin.cast hn i) (Fin.cast hn i) := by
    exact (Equiv.sum_comp (finCongr hn) (fun i => padGram (n := n) G₀ i i)).symm
  change (∑ i : Fin n, padGram (n := n) G₀ i i) = _
  rw [h1, Fin.sum_univ_add]
  simp [padGram, hG₀]

/-- Let `S` be a nonempty set of `r × n` integer matrices, `r ≤ n`, whose rows are linearly
independent and have squared norm `e`, all with Gram `G₀`. Padding with zero rows gives
`|S|` distinct realizations of `G = diag(G₀, 0)`, which has rank `r` and trace `r e`. -/
theorem exists_integer_padded_family {n r e : ℕ} (hrn : r ≤ n)
    {G₀ : Matrix (Fin r) (Fin r) ℤ} {S : Finset (Matrix (Fin r) (Fin n) ℤ)}
    (hS0 : S.Nonempty)
    (hS : ∀ A ∈ S, (∀ i, rowNormSq (A i) = e) ∧
      LinearIndependent ℚ (fun i => (fun j => (A i j : ℚ))) ∧ rowGram A = G₀) :
    ∃ G : Matrix (Fin n) (Fin n) ℤ, ∃ T : Finset (Matrix (Fin n) (Fin n) ℤ),
      G = padGram G₀ ∧ intRank G = r ∧ G.trace = (r : ℤ) * e ∧ T.card = S.card ∧
      ∀ H ∈ T, rowGram H = G ∧ ∃ A ∈ S, H = padZeroRows A := by
  obtain ⟨A₀,hA₀⟩ := hS0
  obtain ⟨he,hli,hg⟩ := hS A₀ hA₀
  let T := S.map ⟨padZeroRows,padZeroRows_injective hrn⟩
  have hG₀r : intRank G₀ = r := by
    rw [← hg, intRank_rowGram]
    have hli' : LinearIndependent ℚ ((A₀.map (Int.castRingHom ℚ)).row) := hli
    simpa only [intRank, Fintype.card_fin] using hli'.rank_matrix
  have hG₀d (i : Fin r) : G₀ i i = (e : ℤ) := by
    rw [← hg,rowGram_diag,he i]
  refine ⟨padGram G₀,T,rfl,intRank_padGram hrn G₀ hG₀r,
    trace_padGram hrn G₀ hG₀d,Finset.card_map _,?_⟩
  intro H hH
  obtain ⟨A,ha,rfl⟩ := Finset.mem_map.mp hH
  exact ⟨(rowGram_padZeroRows A).trans (congrArg padGram (hS A ha).2.2),
    A,ha,rfl⟩

end HadamardCount.Sharpness
