module

public import PSWeakData
import PSEvalProofs
import PSRare
import Mathlib.Algebra.Field.ZMod

/-! Bounding the exceptional rows of signed affine sections by quadratic evaluation rank. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {a b k M n q r t : ℕ}

private theorem quadratic_terms (hr : 1 ≤ r) : Fintype.card (Term r 2) ≤ 4 * r * r := by
  let term : Option (Fin r ⊕ Fin r × Fin r) → Term r 2
    | none => ⟨∅, by simp⟩
    | some (.inl i) => ⟨{i}, by simp⟩
    | some (.inr (i, j)) => ⟨{i, j}, Finset.card_le_two⟩
  have covers : Function.Surjective term := by
    rintro ⟨s, hs⟩
    have cases : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
    rcases cases with h | h | h
    · obtain rfl := Finset.card_eq_zero.mp h
      exact ⟨none, rfl⟩
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
      exact ⟨some (.inl i), rfl⟩
    · obtain ⟨i, j, -, rfl⟩ := Finset.card_eq_two.mp h
      exact ⟨some (.inr (i, j)), rfl⟩
  refine (Fintype.card_le_of_surjective term covers).trans ?_
  rw [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.mul_assoc]
  have := Nat.le_mul_of_pos_right r hr
  omega

/-- Pull back each ambient monomial to coordinates on the row span. Its coefficients
form a matrix carrying quadratic evaluations there to the original evaluations. -/
private theorem quadratic_rank (B : Set (V a)) (hr : 1 ≤ spanDim B) :
    spanDim (values 2 '' B) ≤ 4 * spanDim B * spanDim B := by
  let U := Submodule.span F B
  let e : U ≃ₗ[F] V (spanDim B) := (Module.finBasisOfFinrankEq F U rfl).equivFun
  let A : V (spanDim B) →ₗ[F] V a := U.subtype.comp e.symm.toLinearMap
  let L (i : Fin a) := ((LinearMap.proj i).comp A).toAffineMap
  choose g hg using fun s : Term a 2 => exists_eval_prod_affine s.val L s.property
  let P : Matrix (Term a 2) (Term (spanDim B) 2) F := Matrix.of g
  have hspan : Submodule.span F (values 2 '' B) ≤ LinearMap.range P.mulVecLin := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    let y : U := ⟨x, Submodule.subset_span hx⟩
    refine ⟨values 2 (e y), ?_⟩
    funext s
    refine (hg s (e y)).trans ?_
    change mon (e.symm (e y)).val s.val = mon x s.val
    rw [e.symm_apply_apply]
  refine (Submodule.finrank_mono hspan).trans ?_
  rw [Matrix.finrank_range_mulVecLin]
  exact P.rank_le_card_width.trans (quadratic_terms hr)

private theorem floor_bound {x D : ℕ} (hD : 0 < D) (h : 1 ≤ x / D) :
    x ≤ 2 * D * (x / D) := by
  calc
    x ≤ D * (x / D + 1) := (Nat.lt_mul_div_succ x hD).le
    _ ≤ D * (2 * (x / D)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by rw [← Nat.mul_assoc, Nat.mul_comm D]

/-- The two floors lose at most a factor of four in the number of cells. -/
private theorem record_margin {A S z : ℕ} (hA : 0 < A) (hS : 0 < S)
    (hR : 1 ≤ r * k / A) (hU : 1 ≤ z / S) (hkr : k ≤ 4 * A * r)
    (hq : 8 * A * A * (2 * S) * M * q ≤ k ^ 2 * z) :
    M * q ≤ r * k / A * (z / S) := by
  have rows : k ^ 2 ≤ 8 * A * A * (r * k / A) := by
    calc
      k ^ 2 = k * k := pow_two _
      _ ≤ 4 * A * r * k := Nat.mul_le_mul_right _ hkr
      _ = 4 * A * (r * k) := Nat.mul_assoc _ _ _
      _ ≤ 4 * A * (2 * A * (r * k / A)) := Nat.mul_le_mul_left _ (floor_bound hA hR)
      _ = _ := by rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_right_comm 4 A 2]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 8 * A * A * (2 * S) from
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hA) hA) (Nat.mul_pos (by decide) hS))
  rw [← Nat.mul_assoc]
  refine hq.trans ((Nat.mul_le_mul rows (floor_bound hS hU)).trans_eq ?_)
  ac_rfl

/-- After scaling by M, the description and the tail exponent together cost
at most sixteen times the number of cells. -/
private theorem record_cost {R U : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) (ht : 1 ≤ t)
    (hM : M = 1024 * 2 ^ (2 * b)) (hR : M * r * t ≤ R) (hU : M * n ≤ U)
    (hq : M * q ≤ R * U) :
    (n * (r + t) + r * R + (r + 1) * t * U + R + U + (n + q) + 1) *
      2 ^ (2 * (b + 1) + 4) ≤ R * U := by
  have hpos : 0 < M := hM ▸ Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have hMr := (Nat.le_mul_of_pos_right (M * r) ht).trans hR
  have hMt := (Nat.mul_le_mul_right t (Nat.le_mul_of_pos_right M hr)).trans hR
  have hrR := (Nat.le_mul_of_pos_left r hpos).trans hMr
  have htR := (Nat.le_mul_of_pos_left t hpos).trans hMt
  have hMR := (Nat.le_mul_of_pos_right M hr).trans hMr
  have hMU := (Nat.le_mul_of_pos_right M (hr.trans hrn)).trans hU
  have pair {x y : ℕ} (hx : x ≤ n) (hy : y ≤ R) : M * (x * y) ≤ R * U := by
    rw [← Nat.mul_assoc, Nat.mul_comm R]
    exact Nat.mul_le_mul ((Nat.mul_le_mul_left M hx).trans hU) hy
  have hnr := pair le_rfl hrR
  have hnt := pair le_rfl htR
  have hrows := pair hrn le_rfl
  have hmaps : M * ((r + 1) * t * U) ≤ (R + R) * U := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_add, Nat.mul_one, Nat.add_mul]
    exact Nat.mul_le_mul_right U (Nat.add_le_add hR hMt)
  rw [Nat.add_mul R R] at hmaps
  have hrowSigns : M * R ≤ R * U := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left R hMU
  have hcolSigns := Nat.mul_le_mul_right U hMR
  have hn := hU.trans (Nat.le_mul_of_pos_left U (hr.trans hrR))
  have hunit := (Nat.le_mul_of_pos_right M (hr.trans hrn)).trans hn
  have scale : 16 * 2 ^ (2 * (b + 1) + 4) = M := by
    rw [show 2 * (b + 1) + 4 = 6 + 2 * b by omega, pow_add, ← Nat.mul_assoc,
      show 16 * 2 ^ 6 = (1024 : ℕ) by decide, hM]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 16 by decide)
  rw [Nat.mul_comm _ (2 ^ _), ← Nat.mul_assoc, scale]
  simp only [Nat.mul_add, Nat.mul_one]
  omega

private theorem independent_rows {l : ℕ} (B : Finset (V a))
    (hsize : l ≤ spanDim (values 2 '' (B : Set (V a)))) :
    ∃ X : Fin l → V a, (∀ i, X i ∈ B) ∧ LinearIndependent F (values 2 ∘ X) := by
  obtain ⟨w, hw, -, hind⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq F (values 2 '' (B : Set (V a)))
  have hmem : ∀ i : Fin l, ∃ x ∈ B, values 2 x = w (Fin.castLE hsize i) :=
    fun i => hw (Fin.castLE hsize i)
  choose X hX heq using hmem
  refine ⟨X, hX, ?_⟩
  rw [show values 2 ∘ X = w ∘ Fin.castLE hsize from funext heq]
  exact hind.comp _ (Fin.castLE_injective hsize)

/-- A failure of the section test yields a large signed record at some positive row rank. -/
theorem weak_sections_of_records :
    (∀ d : ℕ, 2 ≤ d → CodeGrowth d) →
    (∀ d : ℕ, 2 ≤ d → EvaluationRank d) →
    (∀ d : ℕ, 2 ≤ d → EvaluationRank d → WeakSampling d) →
    (∀ d : ℕ, WeakRecordTail d) → WeakSections := by
  intro growth rank sampling records d hd
  obtain ⟨A, K, hA, -, grow⟩ := growth d hd
  obtain ⟨S, hS, sample⟩ := sampling d hd (rank d hd)
  let C := K + 1024 * A + 1024 * S + 1024 * (8 * A * A * (2 * S)) + 1
  refine ⟨C, Nat.succ_pos _, ?_⟩
  intro n t k b q _ ht hcolumns hrows hsum htail
  let M := 1024 * 2 ^ (2 * b)
  have hn : 1 ≤ n := by omega
  have he : 0 < 2 ^ (2 * b) := Nat.pow_pos (by decide)
  have hM : 0 < M := Nat.mul_pos (by decide) he
  have hC : 0 < C * 2 ^ (2 * b) := Nat.mul_pos (Nat.succ_pos _) he
  have hK : K ≤ k := by
    have hKC : K ≤ C := by unfold C; omega
    exact hKC.trans ((Nat.le_mul_of_pos_right C he).trans
      ((Nat.le_mul_of_pos_right _ ht).trans hrows))
  have htk : t ≤ k := (Nat.le_mul_of_pos_left _ hC).trans hrows
  have hnkd : n ≤ k ^ d :=
    ((Nat.le_mul_of_pos_left _ hC).trans hcolumns).trans (Nat.pow_le_pow_left htk d)
  have scale (D : ℕ) (hD : 1024 * D ≤ C) : D * M ≤ C * 2 ^ (2 * b) := by
    unfold M
    rw [← Nat.mul_assoc, Nat.mul_comm D]
    exact Nat.mul_le_mul_right _ hD
  have hk : A * M * t ≤ k :=
    (Nat.mul_le_mul_right t (scale A (by unfold C; omega))).trans hrows
  let R (r : ℕ) := r * k / A
  let U := t ^ d / S
  have hR (r : ℕ) : M * r * t ≤ R r := by
    apply (Nat.le_div_iff_mul_le hA).mpr
    exact (show M * r * t * A = r * (A * M * t) by ac_rfl).le.trans (Nat.mul_le_mul_left r hk)
  have hU : M * n ≤ U := by
    apply (Nat.le_div_iff_mul_le hS).mpr
    rw [Nat.mul_comm _ S, ← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right n (scale S (by unfold C; omega))).trans hcolumns
  have hRpos {r : ℕ} (hr : 1 ≤ r) : 1 ≤ R r :=
    (Nat.mul_pos (Nat.mul_pos hM hr) ht).trans_le (hR r)
  have hUbits : 2 ^ (2 * b) ≤ U :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 1024)).trans
      ((Nat.le_mul_of_pos_right M hn).trans hU)
  have hUpos : 1 ≤ U := he.trans_le hUbits
  have hq : 8 * A * A * (2 * S) * M * q ≤ k ^ 2 * t ^ d :=
    (Nat.mul_le_mul_right q (scale _ (by unfold C; omega))).trans htail
  have bound (i : {i : Fin (n + 1) // 1 ≤ i.val ∧ k ≤ 4 * A * i.val}) :=
    records d n t i.val.val (R i.val.val) U (b + 1) (n + q)
      (record_cost i.property.1 (Nat.le_of_lt_succ i.val.isLt) ht rfl (hR _) hU
        (record_margin hA hS (hRpos i.property.1) hUpos i.property.2 hq))
  refine rare_cover _ ?_ bound ?_
  · intro f hf
    unfold SectionTest at hf
    push Not at hf
    obtain ⟨a, h, hat, T, g, σ, hg, -, hmany⟩ := hf
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hmany
    have han : a ≤ n := by omega
    obtain ⟨B, hB, hr, hgrowth⟩ := grow a k hK (han.trans hnkd) _ hmany
    let r := spanDim (B : Set (V a))
    have hrn : r ≤ n := by
      have hdim := Submodule.finrank_le (Submodule.span F (B : Set (V a)))
      rw [Module.finrank_pi, Fintype.card_fin] at hdim
      exact hdim.trans han
    have hkr : k ≤ 4 * A * r := by
      apply Nat.le_of_mul_le_mul_left _ hr
      refine (hgrowth.trans (Nat.mul_le_mul_left A (quadratic_rank _ hr))).trans_eq ?_
      change A * (4 * r * r) = r * (4 * A * r)
      ac_rfl
    have hsize : R r ≤ spanDim (values 2 '' (B : Set (V a))) := by
      apply Nat.le_of_mul_le_mul_left _ hA
      exact (Nat.mul_div_le (r * k) A).trans hgrowth
    obtain ⟨X, hX, hind⟩ := independent_rows B hsize
    obtain ⟨s, α, hlarge⟩ := sample n a t h (R r) U b (hRpos hr)
      hUpos hUbits (Nat.mul_div_le _ _) (eval f) T X g σ hg
      (fun i => (Finset.mem_filter.mp (hB (hX i))).2)
    refine ⟨⟨⟨r, Nat.lt_succ_of_le hrn⟩, hr, hkr⟩, a, T, X, g ∘ s, α, σ ∘ s, ?_, hind, hlarge⟩
    exact Submodule.finrank_mono (Submodule.span_mono (Set.range_subset_iff.mpr hX))
  · rw [pow_add _ n q]
    apply Nat.mul_le_mul_right
    refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_fin]
    exact Nat.lt_two_pow_self

end PolynomialSums
