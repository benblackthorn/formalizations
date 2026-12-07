/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Statements.ListingMethod
import HadamardCount.Listing.Bareiss.Select
import HadamardCount.Listing.Bareiss.GaussJordanIO
import HadamardCount.Listing.Bareiss.GaussJordanLoop
import HadamardCount.Listing.Bareiss.Certifier
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Pivot plans for positive semidefinite matrices

Bareiss elimination returns a certified plan for every integral positive semidefinite
matrix of rank at most `n`, where `n` is the requested number of columns of the realization.
The number of pivot rows is the rank. The denominator is their principal minor, and the
coefficients are the Cramer numerators.
-/

public section

noncomputable section

namespace HadamardCount.Listing.Bareiss

open Matrix Elimination
open scoped BigOperators InnerProductSpace

variable {m n : ℕ}

private abbrev realGram (G : ZMat m m) := (Int.castRingHom ℝ).mapMatrix G

private theorem exists_real_factor (G : ZMat m m) (hG : (realGram G).PosSemidef) :
    ∃ V : Matrix (Fin m) (Fin m) ℝ, realGram G = V * V.transpose := by
  let U : Matrix (Fin m) (Fin m) ℝ := hG.isHermitian.eigenvectorUnitary
  let d : Fin m → ℝ := fun i => Real.sqrt (hG.isHermitian.eigenvalues i)
  refine ⟨U * diagonal d, ?_⟩
  have hd : diagonal d * diagonal d = diagonal hG.isHermitian.eigenvalues := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hG.eigenvalues_nonneg i)
  rw [transpose_mul, diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal d), hd]
  simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial,
    Function.comp_def, RCLike.ofReal_real_eq_id, id_eq, U, Matrix.mul_assoc] using
    hG.isHermitian.spectral_theorem

private abbrev factorRow (V : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (V.row i)

private theorem factor_inner {G : ZMat m m} {V : Matrix (Fin m) (Fin m) ℝ}
    (hV : realGram G = V * V.transpose) (i j : Fin m) :
    ⟪factorRow V i, factorRow V j⟫_ℝ = (G i j : ℝ) := by
  have h := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M i j) hV
  simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom, Matrix.mul_apply,
    Matrix.transpose_apply, factorRow, PiLp.inner_apply, WithLp.ofLp_toLp, Matrix.row,
    RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm] using h.symm

private theorem principal_minor {G : ZMat m m} {V : Matrix (Fin m) (Fin m) ℝ}
    (hV : realGram G = V * V.transpose) {s : Type*} [Fintype s] [DecidableEq s]
    (I : s → Fin m) :
    0 ≤ (G.submatrix I I).det ∧
      (0 < (G.submatrix I I).det ↔ LinearIndependent ℝ (factorRow V ∘ I)) := by
  have hcast : (↑((G.submatrix I I).det) : ℝ) = (Matrix.gram ℝ (factorRow V ∘ I)).det := by
    change Int.castRingHom ℝ _ = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    exact (factor_inner hV (I i) (I j)).symm
  have hn := (Matrix.posSemidef_gram ℝ (factorRow V ∘ I)).det_nonneg
  rw [← hcast] at hn
  have hnonneg : 0 ≤ (G.submatrix I I).det := by exact_mod_cast hn
  refine ⟨hnonneg, ?_⟩
  rw [← Matrix.det_gram_ne_zero_iff_linearIndependent, ← hcast, Int.cast_ne_zero]
  omega

private abbrev pivotSpan (V : Matrix (Fin m) (Fin m) ℝ) (rows : Array (Fin m)) :=
  Submodule.span ℝ (Set.range (factorRow V ∘ pivotRow rows))

private theorem independent_extend {V : Matrix (Fin m) (Fin m) ℝ} (rows : Array (Fin m))
    (i : Fin m) :
    LinearIndependent ℝ (factorRow V ∘ append (pivotRow rows) i) ↔
      LinearIndependent ℝ (factorRow V ∘ pivotRow rows) ∧ factorRow V i ∉ pivotSpan V rows := by
  let e : Option (Fin rows.size) ≃ Fin rows.size ⊕ Fin 1 :=
    (Equiv.optionEquivSumPUnit.{0} _).trans (Equiv.sumCongr (Equiv.refl _) (Equiv.ofUnique _ _))
  rw [← linearIndependent_equiv e, linearIndependent_option]
  rfl

private theorem factor_span_rank {G : ZMat m m} {V : Matrix (Fin m) (Fin m) ℝ}
    (hV : realGram G = V * V.transpose) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (factorRow V))) = (realGram G).rank := by
  let e : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] (Fin m → ℝ) := WithLp.linearEquiv 2 ℝ _
  have he : V.row = e.toLinearMap ∘ factorRow V := rfl
  rw [hV, Matrix.rank_self_mul_transpose, Matrix.rank_eq_finrank_span_row, he, Set.range_comp,
    ← Submodule.map_span, LinearEquiv.finrank_map_eq]

private theorem cramer_certificate {G : ZMat m m} {V : Matrix (Fin m) (Fin m) ℝ}
    (hV : realGram G = V * V.transpose) (rows : Array (Fin m))
    (cover : ∀ i, factorRow V i ∈ pivotSpan V rows) (i j : Fin m) :
    (G.submatrix (pivotRow rows) (pivotRow rows)).det * G i j =
      ∑ a, cramerCoeff G (pivotRow rows) i a * G (pivotRow rows a) j := by
  let I := pivotRow rows
  let H := G.submatrix I I
  obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (cover i)
  have hxleft (j : Fin m) : (G j i : ℝ) = ∑ a, x a * (G j (I a) : ℝ) := by
    have h := congrArg (fun v => ⟪factorRow V j, v⟫_ℝ) hx
    simpa only [inner_sum, real_inner_smul_right, Function.comp_apply, factor_inner hV] using h.symm
  have hxright : (G i j : ℝ) = ∑ a, x a * (G (I a) j : ℝ) := by
    have h := congrArg (fun v => ⟪v, factorRow V j⟫_ℝ) hx
    simpa only [sum_inner, real_inner_smul_left, Function.comp_apply, factor_inner hV] using h.symm
  let Hreal := (Int.castRingHom ℝ).mapMatrix H
  have hmul : Hreal *ᵥ x = fun a => (G (I a) i : ℝ) := by
    funext a
    simpa only [Hreal, H, Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.submatrix_apply, Int.coe_castRingHom, mul_comm] using (hxleft (I a)).symm
  have hcramer : Hreal.cramer (Hreal *ᵥ x) = Hreal.det • x := by
    rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hcoeff (a : Fin rows.size) :
      (cramerCoeff G I i a : ℝ) = (H.det : ℝ) * x a := by
    have h := congrFun hcramer a
    rw [hmul] at h
    rw [Matrix.cramer_apply] at h
    rw [cramerCoeff, Matrix.cramer_apply]
    change (Hreal.updateCol a (fun b => (G (I b) i : ℝ))).det = Hreal.det * x a at h
    have hu : (Int.castRingHom ℝ).mapMatrix (H.updateCol a (fun b => G (I b) i)) =
        Hreal.updateCol a (fun b => (G (I b) i : ℝ)) := by
      ext b c
      by_cases hc : c = a
      · subst c
        simp [Matrix.updateCol_self]
      · simp [Matrix.updateCol_ne hc, Hreal]
    change Int.castRingHom ℝ _ = Int.castRingHom ℝ _ * x a
    rwa [RingHom.map_det, RingHom.map_det, hu]
  change H.det * G i j = ∑ a, cramerCoeff G I i a * G (I a) j
  apply Int.cast_injective (α := ℝ)
  push_cast
  have hd : (H.map fun z : ℤ => (z : ℝ)).det = (H.det : ℝ) :=
    (RingHom.map_det (Int.castRingHom ℝ) H).symm
  rw [hd, hxright, Finset.mul_sum]
  simp only [hcoeff, mul_assoc]

private theorem input_fits (G : ZMat m m) (n : ℕ) (i j : Fin m) :
    (G i j).natAbs ≤ 2 ^ coeffBits m n (gramBits G) := by
  refine (input_entry_fits G i j).trans (Nat.pow_le_pow_right (by decide) ?_)
  have h := minorBits_le m n (gramBits G)
  unfold minorBits at h
  nlinarith

private abbrev coefficientWidth (G : ZMat m m) (n : ℕ) := coeffBits m n (gramBits G)

private structure Condensation (G : ZMat m m) (V : Matrix (Fin m) (Fin m) ℝ)
    (k : ℕ) (s : Schur m (coefficientWidth G n)) : Prop where
  short : s.pivots.size ≤ k
  prev : s.prev.val = (G.submatrix (pivotRow s.pivots) (pivotRow s.pivots)).det
  positive : 0 < s.prev.val
  table : Represents s.table m m (idealTable G s.pivots)
  covers : ∀ i : Fin m, i.val < k → factorRow V i ∈ pivotSpan V s.pivots

private theorem condensation_cell {G : ZMat m m} {V : Matrix (Fin m) (Fin m) ℝ}
    {k : ℕ} {s : Schur m (coefficientWidth G n)} (h : Condensation G V k s)
    (i j : Fin m) :
    ∃ x, Returns (s.table.read i.val j.val) x ∧
      x.val = singleMinor G (pivotRow s.pivots) i j := by
  obtain ⟨x, hx, he⟩ := h.table.2.2 i.val i.isLt j.val j.isLt
  exact ⟨x, hx, he.trans (idealAt G s.pivots i j)⟩

private theorem condense {G : ZMat m m} {V : Matrix (Fin m) (Fin m) ℝ}
    {k : Fin m} {s : Schur m (coefficientWidth G n)} (h : Condensation G V k.val s)
    (p : Word (coefficientWidth G n)) (hp : p.val = singleMinor G (pivotRow s.pivots) k k) :
    ∃ T : Grid m (coefficientWidth G n), Returns (grid m m (fun i j => do
      let x ← s.table.read i j
      let a ← s.table.read i k.val
      let c ← s.table.read k.val j
      quotient p x a c s.prev)) T ∧ Represents T m m (idealTable G (s.pivots.push k)) := by
  apply grid_preserves _ _ _ _ le_rfl (by omega)
  intro i hi j hj
  let I := pivotRow s.pivots
  let a : Fin m := ⟨i, hi⟩
  let b : Fin m := ⟨j, hj⟩
  obtain ⟨x, hx, ex⟩ := condensation_cell h a b
  obtain ⟨u, hu, eu⟩ := condensation_cell h a k
  obtain ⟨v, hv, ev⟩ := condensation_cell h k b
  let y := singleMinor G (append I k) a b
  have hs := h.short
  have hw : y.natAbs ≤ 2 ^ coefficientWidth G n :=
    input_minor_fits G _ _ (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
  have he : p.val * x.val - u.val * v.val = s.prev.val * y := by
    rw [hp, ex, eu, ev, h.prev]
    exact step_identity G I k a b (h.prev ▸ ne_of_gt h.positive)
  refine ⟨⟨y, hw⟩, hx.bind (hu.bind (hv.bind ⟨12, ?_⟩)), ?_⟩
  · intro fuel hf
    exact quotient_of_identity _ _ _ _ _ _ (ne_of_gt h.positive) he hw fuel hf
  · change y = idealTable G (s.pivots.push k) a.val b.val
    rw [idealAt, pushed_cell]

private theorem select_one {G : ZMat m m}
    {V : Matrix (Fin m) (Fin m) ℝ} (hV : realGram G = V * V.transpose)
    (hrank : (realGram G).rank ≤ n) {k : ℕ} (hk : k < m)
    {s : Schur m (coefficientWidth G n)} (h : Condensation G V k s) :
    ∃ S, Returns (selectOne n k s) S ∧ Condensation G V (k + 1) S := by
  let K : Fin m := ⟨k, hk⟩
  let I := pivotRow s.pivots
  obtain ⟨p, read, hp⟩ := condensation_cell h K K
  obtain ⟨hnonneg, hpivot⟩ := principal_minor hV (append I K)
  change 0 ≤ singleMinor G I K K at hnonneg
  change (0 < singleMinor G I K K ↔ _) at hpivot
  rw [← hp] at hnonneg hpivot
  have hshort := h.short
  have hbound : s.pivots.size < m := lt_of_le_of_lt hshort hk
  by_cases hpos : 0 < p.val
  · have hli := hpivot.mp hpos
    have hn : s.pivots.size < n := by
      have hspan : Submodule.span ℝ (Set.range (factorRow V ∘ append I K)) ≤
          Submodule.span ℝ (Set.range (factorRow V)) :=
        Submodule.span_mono (Set.range_comp_subset_range _ _)
      have hdim := Submodule.finrank_mono hspan
      rw [finrank_span_eq_card hli, factor_span_rank hV] at hdim
      simp only [Fintype.card_sum, Fintype.card_fin] at hdim
      omega
    obtain ⟨T, hT, eT⟩ := condense h p hp
    let out : Schur m (coefficientWidth G n) := ⟨T, p, s.pivots.push K⟩
    refine ⟨out, ?_, ⟨by simp [out, hshort], hp.trans (pushed_det G _ _).symm, hpos, eT, ?_⟩⟩
    · unfold selectOne
      apply Returns.bind (Returns.check _ hk)
      apply Returns.bind read
      apply Returns.bind (Returns.instr 4 _ .gt (by rw [Int.compare_eq_gt.mpr hpos]))
      apply Returns.bind (Returns.check _ (show s.pivots.size < n ∧ s.pivots.size < m from
        ⟨hn, hbound⟩))
      apply Returns.bind (Returns.instr _ _ (s.pivots.push K) rfl)
      exact hT.bind (Returns.pure _)
    · intro i hi
      have hold : pivotSpan V s.pivots ≤ pivotSpan V (s.pivots.push K) := by
        apply Submodule.span_mono
        rintro _ ⟨a, rfl⟩
        exact ⟨pushedEquiv s.pivots K (Sum.inl a), congrArg (factorRow V) (push_row _ _ _)⟩
      by_cases hik : i.val < k
      · exact hold (h.covers i hik)
      · have hEq : i = K := Fin.ext (by change i.val = k; omega)
        subst i
        exact Submodule.subset_span ⟨pushedEquiv s.pivots K (Sum.inr 0),
          congrArg (factorRow V) (push_row _ _ _)⟩
  · have hp0 : p.val = 0 := by omega
    refine ⟨s, ?_, ⟨by omega, h.prev, h.positive, h.table, ?_⟩⟩
    · unfold selectOne
      apply Returns.bind (Returns.check _ hk)
      apply Returns.bind read
      apply Returns.bind (Returns.instr 4 _ .eq (by simp [hp0]))
      exact Returns.pure _
    · intro i hi
      by_cases hik : i.val < k
      · exact h.covers i hik
      · have hEq : i = K := Fin.ext (by change i.val = k; omega)
        subst i
        by_contra hmem
        have hli : LinearIndependent ℝ (factorRow V ∘ I) :=
          (principal_minor hV I).2.mp (h.prev ▸ h.positive)
        exact hpos (hpivot.mpr ((independent_extend s.pivots K).mpr ⟨hli, hmem⟩))

private theorem select_semidefinite {G : ZMat m m}
    {V : Matrix (Fin m) (Fin m) ℝ} (hV : realGram G = V * V.transpose)
    (hrank : (realGram G).rank ≤ n) :
    ∃ rows, Returns (select (b := coefficientWidth G n) n G) rows ∧ rows.size ≤ m ∧
      LinearIndependent ℝ (factorRow V ∘ pivotRow rows) ∧
      ∀ i, factorRow V i ∈ pivotSpan V rows := by
  let xs : Array (Fin m) := #[]
  obtain ⟨T, hT, eT⟩ : ∃ T : Grid m (coefficientWidth G n),
      Returns (grid m m (inputWord G)) T ∧ Represents T m m (idealTable G xs) := by
    apply grid_preserves _ _ _ _ le_rfl (by omega)
    intro i hi j hj
    let I : Fin m := ⟨i, hi⟩
    let J : Fin m := ⟨j, hj⟩
    have hw := input_fits G n I J
    refine ⟨⟨G I J, hw⟩, input_success G _ I J hw, ?_⟩
    change G I J = idealTable G xs I.val J.val
    rw [idealAt, empty_cell G]
  let S : Schur m (coefficientWidth G n) := ⟨T, Word.one _, xs⟩
  have h0 : Condensation G V 0 S := by
    refine ⟨le_rfl, ?_, (show (0 : ℤ) < 1 by decide), eT, by omega⟩
    exact (empty_den G (pivotRow xs)).symm
  obtain ⟨Y, hY, eY⟩ := loop_preserves (selectOne n) (Condensation G V) S m h0
    (fun k hk s hs => select_one hV hrank hk hs)
  refine ⟨Y.pivots, ?_, eY.short, (principal_minor hV _).2.mp (eY.prev ▸ eY.positive),
    fun i => eY.covers i i.isLt⟩
  unfold select
  apply Returns.bind hT
  apply Returns.bind hY
  exact Returns.pure _

private theorem pivot_count {G : ZMat m m} {V : Matrix (Fin m) (Fin m) ℝ}
    (hV : realGram G = V * V.transpose) {rows : Array (Fin m)}
    (hli : LinearIndependent ℝ (factorRow V ∘ pivotRow rows))
    (cover : ∀ i, factorRow V i ∈ pivotSpan V rows) :
    rows.size = (realGram G).rank := by
  have hspan : Submodule.span ℝ (Set.range (factorRow V)) = pivotSpan V rows :=
    le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact cover i))
      (Submodule.span_mono (Set.range_comp_subset_range _ _))
  rw [← factor_span_rank hV, hspan, finrank_span_eq_card hli, Fintype.card_fin]

private theorem propose_for_pivots {G : ZMat m m} (rows : Array (Fin m))
    (hm : rows.size ≤ m) (hn : rows.size ≤ n)
    (pos : ∀ {q : ℕ} (hq : q ≤ rows.size), 0 < GaussJordan.den G (pivotRow rows) hq) :
    ∃ R : BareissRun m (coefficientWidth G n),
      Returns (proposeFromRows (coefficientWidth G n) n G rows) R ∧
      R.rows = rows ∧ R.den.val = (G.submatrix (pivotRow rows) (pivotRow rows)).det ∧
      ∀ i a, R.plan.coeff i a = cramerCoeff G (pivotRow R.rows) i a := by
  let I := pivotRow rows
  obtain ⟨X, hX, Xrep⟩ := GaussJordan.initialGrid_returns G rows hm (input_fits G n)
  obtain ⟨Y, hY, hd, Yrep⟩ := GaussJordan.loop_run_pos (n := n) G I hm pos X Xrep
  have hcells (i : Fin m) (a : Fin rows.size) :
      ∃ v, Returns (Y.1.read a.val (rows.size + i.val)) v ∧ v.val = cramerCoeff G I i a := by
    have hi := i.isLt
    have hcol : rows.size + i.val < rows.size + m := by omega
    obtain ⟨v, read, he⟩ := Yrep.2.2 a.val a.isLt _ hcol
    have aug : GaussJordan.augCol I ⟨rows.size + i.val, hcol⟩ = i := by
      have hj : ¬ rows.size + i.val < rows.size := by omega
      unfold GaussJordan.augCol
      rw [dite_eq_right hj]
      apply Fin.ext
      change rows.size + i.val - rows.size = i.val
      exact Nat.add_sub_cancel_left _ _
    rw [GaussJordan.augmented_at _ a.isLt hcol] at he
    change v.val = cramerCoeff G I (GaussJordan.augCol I ⟨_, hcol⟩) a at he
    rw [aug] at he
    exact ⟨v, read, he⟩
  obtain ⟨C, hC, hcoeff⟩ := GaussJordan.finalVector_returns Y.1 (cramerCoeff G I) hcells
  let R : BareissRun m (coefficientWidth G n) := ⟨rows, hm, Y.2, C⟩
  refine ⟨R, ?_, rfl, hd, hcoeff⟩
  unfold proposeFromRows
  exact (Returns.check _ ⟨hm, hn⟩).bind (hX.bind (hY.bind (hC.bind (Returns.pure _))))

/-- Bareiss elimination returns a certified plan for an integral positive semidefinite
matrix of rank at most `n`, with its rank, principal minor and Cramer numerators. -/
theorem semidefinite_pivot_search (G : ZMat m m)
    (hG : ((Int.castRingHom ℝ).mapMatrix G).PosSemidef)
    (hrank : ((Int.castRingHom ℝ).mapMatrix G).rank ≤ n) :
    ∃ P : Plan m, (certifiedPlan n G).plan = some P ∧ P.Certified n G ∧
      P.r = ((Int.castRingHom ℝ).mapMatrix G).rank ∧ P.den = (G.submatrix P.row P.row).det ∧
      ∀ i a, P.coeff i a = cramerCoeff G P.row i a := by
  obtain ⟨V, hV⟩ := exists_real_factor G hG
  obtain ⟨rows, hselect, hm, hli, cover⟩ := select_semidefinite hV hrank
  have hr := pivot_count hV hli cover
  have pos {q : ℕ} (hq : q ≤ rows.size) : 0 < GaussJordan.den G (pivotRow rows) hq :=
    (principal_minor hV _).2.mpr (hli.comp (Fin.castLE hq) (Fin.castLE_injective hq))
  obtain ⟨R, hR, hrows, hden, hcoeff⟩ := propose_for_pivots rows hm (hr.trans_le hrank) pos
  have hprop : Returns (propose (coeffBits m n (gramBits G)) n G) R := by
    rw [propose_eq_bind_fromRows]
    exact hselect.bind hR
  subst rows
  have hcert : R.plan.Certified n G := by
    refine ⟨?_, hr.trans_le hrank, fun a b h => hli.injective (congrArg (factorRow V) h), ?_⟩
    · change 0 < R.den.val
      rw [hden]
      exact (principal_minor hV _).2.mpr hli
    · intro i j
      change R.den.val * G i j = ∑ a, R.plan.coeff i a * G (pivotRow R.rows a) j
      simp only [hden, hcoeff]
      exact cramer_certificate hV R.rows cover i j
  obtain ⟨hd, hc⟩ := GaussJordan.output_widths G (pivotRow R.rows) R.short
  have hout : (certifiedPlan n G).plan = some R.plan := by
    apply certifiedPlan_at_bits_of_small_run n (gramBits G) G R hprop.good hcert
      (2 ^ minorBits m (gramBits G)) (2 ^ gramBits G)
    · rwa [hden]
    · intro i a
      rw [hcoeff]
      exact hc i a
    · exact input_entry_fits G
    · exact certification_margin m n (gramBits G)
  exact ⟨R.plan, hout, hcert, hr, hden, hcoeff⟩

end HadamardCount.Listing.Bareiss

namespace HadamardCount.Listing

/-- The functional model uses the certified Bareiss plan on every integral positive
semidefinite input of rank at most the requested realization width `n`. -/
theorem realizable_plan : RealizablePlan := by
  intro t n G hG hrank
  obtain ⟨P, hp, hc, hr, hd, hcoeff⟩ := Bareiss.semidefinite_pivot_search G hG hrank
  refine ⟨P, hp, hc, hr, hd, hcoeff, fun A hA => (P.forces hc hA).symm, ?_⟩
  have hdiag : nonnegative G = true := (nonnegative_iff G).mpr (fun i => by
    have h := hG.diag_nonneg (i := i)
    change (0 : ℝ) ≤ (G i i : ℝ) at h
    exact_mod_cast h)
  intro D B σ output s
  simp only [program_eq, hdiag, ite_true, hp, withPlan]

end HadamardCount.Listing
