/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Sharpness.GramCore
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Many integer matrices with one Gram for Proposition 4.1(2)

The number of box vectors in a rational subspace, a lower bound on the number of
`r`-tuples of linearly independent vectors from a set, and the pigeonhole step of the
proof of Proposition 4.1(2): among the `r`-tuples of independent vectors from one shell of
the box `[-L, L]^n`, some Gram is realized by many of them
(`exists_shell_realizations`).
-/

public section

namespace HadamardCount.Sharpness

open Matrix Module Submodule
open scoped BigOperators Classical

/-- An integer vector as a rational vector. Independence of integer rows is taken
over `ℚ`. -/
@[expose]
def ratRow {n : ℕ} (v : Fin n → ℤ) : Fin n → ℚ :=
  fun j => v j

/-- At most `(2L + 1)^(dim V)` vectors of the box `[-L, L]^n` lie in a rational
subspace `V`. The proof uses an injective coordinate projection. -/
theorem card_intBox_submodule_le {n L : ℕ} (V : Submodule ℚ (Fin n → ℚ)) :
    ((intBox n L).filter (fun v => ratRow v ∈ V)).card ≤
      (2 * L + 1) ^ Module.finrank ℚ V := by
  classical
  let ev : Fin n → Module.Dual ℚ V := fun i =>
    { toFun := fun v => v.1 i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨T, hT, hmax⟩ := exists_maximal_linearIndepOn ℚ ev
  have hcard : Fintype.card T ≤ Module.finrank ℚ V := by
    have h := LinearIndependent.fintype_card_le_finrank
      (show LinearIndependent ℚ (fun i : T => ev i) from hT)
    rwa [Subspace.dual_finrank_eq] at h
  let restr : (Fin n → ℤ) → T → ℤ := fun a i => a i.1
  let S := (intBox n L).filter fun v => ratRow v ∈ V
  have hinj : Set.InjOn restr (S : Set (Fin n → ℤ)) := by
    intro a ha b hb hab
    let u : V := ⟨ratRow a, (Finset.mem_filter.mp ha).2⟩
    let v : V := ⟨ratRow b, (Finset.mem_filter.mp hb).2⟩
    let w : V := u - v
    let ew : Module.Dual ℚ V →ₗ[ℚ] ℚ :=
      { toFun := fun f => f w
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hp (i : Fin n) (hi : i ∈ T) : ev i w = 0 := by
      have ht := congrFun hab ⟨i, hi⟩
      change a i = b i at ht
      change ((a i : ℤ) : ℚ) - ((b i : ℤ) : ℚ) = 0
      rw [ht, sub_self]
    have hs : Submodule.span ℚ (ev '' T) ≤ LinearMap.ker ew := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      exact LinearMap.mem_ker.mpr (hp i hi)
    funext i
    have h0 : ev i w = 0 := by
      by_cases hi : i ∈ T
      · exact hp i hi
      · obtain ⟨c, hc, hh⟩ := hmax i hi
        have he : c * ev i w = 0 := LinearMap.mem_ker.mp (hs hh)
        exact (mul_eq_zero.mp he).resolve_left hc
    change ((a i : ℤ) : ℚ) - ((b i : ℤ) : ℚ) = 0 at h0
    exact_mod_cast sub_eq_zero.mp h0
  let U := Fintype.piFinset (fun _ : T => Finset.Icc (-(L : ℤ)) L)
  have hsub : S.image restr ⊆ U := by
    intro f hf
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hf
    exact Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_Icc.mpr (mem_intBox.mp (Finset.mem_filter.mp ha).1 i.1)
  have hU : U.card = (2 * L + 1) ^ Fintype.card T := by
    change (Fintype.piFinset (fun _ : T => Finset.Icc (-(L : ℤ)) L)).card = _
    rw [Fintype.card_piFinset]
    simp only [card_intInterval, Finset.prod_const, Finset.card_univ]
  calc
    S.card = (S.image restr).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ U.card := Finset.card_le_card hsub
    _ ≤ _ := hU.le.trans (Nat.pow_le_pow_right (by omega) hcard)

/-- The `r`-tuples of vectors of `S` that are linearly independent over `ℚ`. -/
@[expose]
noncomputable def independentRows {n : ℕ} (S : Finset (Fin n → ℤ)) (r : ℕ) :
    Finset (Fin r → Fin n → ℤ) := by
  classical
  exact (Fintype.piFinset (fun _ => S)).filter
    (fun A => LinearIndependent ℚ (fun i => ratRow (A i)))

private theorem mem_independentRows {n r : ℕ} (S : Finset (Fin n → ℤ))
    (A : Fin r → Fin n → ℤ) :
    A ∈ independentRows S r ↔ (∀ i, A i ∈ S) ∧ LinearIndependent ℚ (fun i =>
      ratRow (A i)) := by
  classical
  unfold independentRows
  exact Finset.mem_filter.trans (and_congr Fintype.mem_piFinset Iff.rfl)

/-- If `S ⊆ [-L, L]^n` has at least `b + (2L + 1)^r` elements, then at least `b^r` of the
`r`-tuples of vectors of `S` are linearly independent. The rows are chosen one at a time:
the span of fewer than `r` rows holds at most `(2L + 1)^r` vectors of the box, so each
row has at least `b` choices. -/
theorem pow_le_card_independentRows {n L r b : ℕ} {S : Finset (Fin n → ℤ)}
    (hS : S ⊆ intBox n L) (hb : b + (2 * L + 1) ^ r ≤ S.card) :
    b ^ r ≤ (independentRows S r).card := by
  classical
  induction r with
  | zero =>
      rw [pow_zero]
      exact Finset.card_pos.mpr ⟨(fun i => Fin.elim0 i), (mem_independentRows _ _).2
        ⟨fun i => i.elim0, linearIndependent_empty_type⟩⟩
  | succ r ih =>
      have hr : (2 * L + 1) ^ r ≤ (2 * L + 1) ^ (r + 1) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
      specialize ih ((Nat.add_le_add_left hr _).trans hb)
      let P := independentRows S r
      let extensions (A : Fin r → Fin n → ℤ) :=
        S.filter (fun v => ratRow v ∉ Submodule.span ℚ (Set.range (fun i => ratRow (A i))))
      have hExt (A : Fin r → Fin n → ℤ) : b ≤ (extensions A).card := by
        let V := Submodule.span ℚ (Set.range (fun i => ratRow (A i)))
        have hdim : Module.finrank ℚ V ≤ r := by
          simpa [V, Set.finrank] using finrank_range_le_card (R := ℚ) (fun i => ratRow (A i))
        let excluded := S.filter (fun v => ratRow v ∈ V)
        have he : excluded.card ≤ (2 * L + 1) ^ (r + 1) := by
          have hc : excluded ⊆ (intBox n L).filter (fun v => ratRow v ∈ V) :=
            Finset.filter_subset_filter _ hS
          exact (Finset.card_le_card hc).trans <|
            card_intBox_submodule_le V |>.trans <|
            Nat.pow_le_pow_right (by omega) (hdim.trans (Nat.le_succ _))
        have hpart : excluded.card + (extensions A).card = S.card := by
          simpa [excluded, extensions, V] using
            (Finset.card_filter_add_card_filter_not (s := S) (p := fun v => ratRow v ∈ V))
        omega
      let sn (A : Fin r → Fin n → ℤ) (v : Fin n → ℤ) :
          Fin (r+1) → Fin n → ℤ := Fin.snoc (α := fun _ => Fin n → ℤ) A v
      let graft : (Σ _ : Fin r → Fin n → ℤ, Fin n → ℤ) ↪
          Fin (r+1) → Fin n → ℤ :=
        ⟨fun p => sn p.1 p.2, by
          rintro ⟨A,a⟩ ⟨B,b'⟩ hab
          change sn A a = sn B b' at hab
          have h₁ := congrArg (fun f : Fin (r+1) → Fin n → ℤ => Fin.init f) hab
          have h₂ := congrFun hab (Fin.last r)
          change Fin.init (sn A a) = Fin.init (sn B b') at h₁
          simp only [sn, Fin.init_snoc] at h₁
          change sn A a (Fin.last r) = sn B b' (Fin.last r) at h₂
          simp only [sn, Fin.snoc_last] at h₂
          subst B; subst b'; rfl⟩
      have hsub : (P.sigma extensions).map graft ⊆ independentRows S (r+1) := by
        intro A hA
        obtain ⟨⟨B,v⟩, h, rfl⟩ := Finset.mem_map.mp hA
        obtain ⟨hB,hv⟩ := Finset.mem_sigma.mp h
        obtain ⟨hBin,hBli⟩ := (mem_independentRows S B).1 hB
        obtain ⟨hvin,hvout⟩ := Finset.mem_filter.mp hv
        apply (mem_independentRows S _).2
        change (∀ i : Fin (r+1), sn B v i ∈ S) ∧
          LinearIndependent ℚ (fun i => ratRow (sn B v i))
        constructor
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · simpa only [sn, Fin.snoc_last] using hvin
          · intro j
            simpa only [sn, Fin.snoc_castSucc] using hBin j
        · have hh : (fun i => ratRow (sn B v i)) =
              (Fin.snoc (fun i => ratRow (B i)) (ratRow v) : Fin (r+1) → Fin n → ℚ) := by
            funext i
            exact Fin.lastCases (by simp only [sn, Fin.snoc_last])
              (fun _ => by simp only [sn, Fin.snoc_castSucc]) i
          rw [hh, linearIndependent_finSnoc]
          exact ⟨hBli,hvout⟩
      calc
        b ^ (r + 1) = b ^ r * b := pow_succ _ _
        _ ≤ P.card * b := Nat.mul_le_mul_right _ ih
        _ = ∑ _ ∈ P, b := by simp
        _ ≤ ∑ A ∈ P, (extensions A).card := Finset.sum_le_sum fun A _ => hExt A
        _ = ((P.sigma extensions).map graft).card := by rw [Finset.card_map, Finset.card_sigma]
        _ ≤ _ := Finset.card_le_card hsub

/-- If every row of `A` has squared norm `e`, every entry of `AAᵀ` above the diagonal lies
in `[-e, e]`. -/
theorem rowGram_mem_normSqInterval {r n e : ℕ} (A : Matrix (Fin r) (Fin n) ℤ)
    (hA : ∀ i, rowNormSq (A i) = e) (p : OffDiagonal r) :
    gramData A p ∈ Finset.Icc (-(e : ℤ)) e := by
  classical
  let i := p.1.1
  let j := p.1.2
  have hs (a b : ℤ) : 0 ≤ a * a + b * b - 2 * (a * b) := by nlinarith [sq_nonneg (a - b)]
  have ht (a b : ℤ) : 0 ≤ a * a + b * b + 2 * (a * b) := by nlinarith [sq_nonneg (a + b)]
  have hh₁ := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin n)))
    (fun k _ => hs (A i k) (A j k))
  have hh₂ := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin n)))
    (fun k _ => ht (A i k) (A j k))
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← cast_rowNormSq, ← cast_rowNormSq, hA i, hA j] at hh₁
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← cast_rowNormSq, ← cast_rowNormSq, hA i, hA j] at hh₂
  change rowGram A i j ∈ _
  rw [rowGram_apply, Finset.mem_Icc]
  omega

/-- The pigeonhole step of Proposition 4.1(2). If `n L² ≤ E`, `b ≥ 1` and
`(E + 1)(b + (2L + 1)^r) ≤ (2L + 1)^n`, there are `e ≤ E`, an `r × r` matrix `G₀` and a
nonempty set `S` of `r × n` integer matrices with Gram `G₀`, whose rows are linearly
independent and have squared norm `e`, such that
`b^r ≤ (2E + 1)^(r(r - 1)/2) · |S|`. -/
theorem exists_shell_realizations {n L E r b : ℕ} (hE : n * L ^ 2 ≤ E) (hb : 1 ≤ b)
    (hlarge : (E + 1) * (b + (2 * L + 1) ^ r) ≤ (2 * L + 1) ^ n) :
    ∃ e ≤ E, ∃ G₀ : Matrix (Fin r) (Fin r) ℤ, ∃ S : Finset (Matrix (Fin r) (Fin n) ℤ),
      S.Nonempty ∧
      (∀ A ∈ S, (∀ i, rowNormSq (A i) = e) ∧
        LinearIndependent ℚ (fun i => ratRow (A i)) ∧ rowGram A = G₀) ∧
      b ^ r ≤ (2 * E + 1) ^ Fintype.card (OffDiagonal r) * S.card := by
  classical
  obtain ⟨e, he, hs⟩ := exists_large_shell n L E hE
  let U := intShell n L e
  have hU : b + (2 * L + 1) ^ r ≤ U.card := by
    exact Nat.le_of_mul_le_mul_left (hlarge.trans hs) (by omega)
  let T := independentRows U r
  have hT : b ^ r ≤ T.card :=
    pow_le_card_independentRows (Finset.filter_subset _ _) hU
  have hpos : T.Nonempty := Finset.card_pos.mp
    ((pow_pos (show 0 < b by omega) _).trans_le hT)
  let data (A : Fin r → Fin n → ℤ) := gramData (Matrix.of A)
  obtain ⟨q, hq, hf⟩ := exists_card_le_card_image_mul_card_fiber T hpos data
  obtain ⟨A₀, hA₀, hq₀⟩ := Finset.mem_image.mp hq
  let S := T.filter fun A => data A = q
  let out := S.map (Matrix.of : (Fin r → Fin n → ℤ) ≃ Matrix (Fin r)
    (Fin n) ℤ).toEmbedding
  have hUe (A : Fin r → Fin n → ℤ) (hA : A ∈ T) :
      ∀ i, rowNormSq (A i) = e := by
    intro i
    exact (Finset.mem_filter.mp (((mem_independentRows _ _).mp hA).1 i)).2
  refine ⟨e, he, rowGram (Matrix.of A₀), out, ?_, ?_, ?_⟩
  · exact ⟨Matrix.of A₀, Finset.mem_map.mpr ⟨A₀, Finset.mem_filter.mpr ⟨hA₀, hq₀⟩,
      rfl⟩⟩
  · intro A hA
    obtain ⟨a, ha', rfl⟩ := Finset.mem_map.mp hA
    obtain ⟨ha, hq'⟩ := Finset.mem_filter.mp ha'
    exact ⟨hUe a ha, ((mem_independentRows _ _).mp ha).2,
      rowGram_eq_of_gramData_eq (fun i => (hUe a ha i).trans (hUe A₀ hA₀ i).symm)
        (hq'.trans hq₀.symm)⟩
  · have hsub : T.image data ⊆ Fintype.piFinset
        (fun _ : OffDiagonal r => Finset.Icc (-(e : ℤ)) e) := by
      intro f hf'
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hf'
      exact Fintype.mem_piFinset.mpr (rowGram_mem_normSqInterval (Matrix.of A) (hUe A hA))
    have himage : (T.image data).card ≤ (2 * E + 1) ^ Fintype.card (OffDiagonal r) := by
      refine (Finset.card_le_card hsub).trans ?_
      simp only [Fintype.card_piFinset, card_intInterval, Finset.prod_const, Finset.card_univ]
      exact Nat.pow_le_pow_left (by omega) _
    rw [show out.card = S.card from Finset.card_map _]
    exact hT.trans (hf.trans (Nat.mul_le_mul_right _ himage))

end HadamardCount.Sharpness
