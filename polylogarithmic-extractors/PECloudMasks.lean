module

public import PEAtomTagSupport
public import PEBlockCutCorner
import PEAlmostBilinear

public section
noncomputable section

/-! # Completing the opposite corner by duality -/

section

namespace PolylogExtractors.Amplify
open LinearMap Module Six
local notation "𝔽" => ZMod 2

variable {ι E : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup E] [Module 𝔽 E]

/-- Write the transpose on families of block functionals. -/
private def blockTranspose : ((ι → E) →ₗ[𝔽] (ι → E)) →ₗ[𝔽]
    ((ι → Dual 𝔽 E) →ₗ[𝔽] (ι → Dual 𝔽 E)) :=
  (lsum 𝔽 (fun _ : ι => E) 𝔽 (M := 𝔽)).symm.conj.toLinearMap.comp Dual.transpose

private theorem transpose_comp (A B : (ι → E) →ₗ[𝔽] (ι → E)) :
    blockTranspose (A.comp B) = (blockTranspose B).comp (blockTranspose A) :=
  (lsum 𝔽 (fun _ : ι => E) 𝔽 (M := 𝔽)).symm.conj_comp A.dualMap B.dualMap

private theorem transpose_diagonal (u : ι → E →ₗ[𝔽] E) :
    blockTranspose (diagonal u) = diagonal (fun i => (u i).dualMap) := by
  apply LinearMap.ext
  intro f
  funext i
  apply LinearMap.ext
  intro x
  change lsum 𝔽 (fun _ : ι => E) 𝔽 f (diagonal u (Pi.single i x)) = f i (u i x)
  have e : diagonal u (Pi.single i x) = Pi.single i (u i x) :=
    funext fun j => LinearMap.apply_single u i j x
  rw [e, lsum_piSingle]

private theorem transpose_mask (I : Finset ι) :
    blockTranspose (mask E I) = mask (Dual 𝔽 E) I := by
  let u : ι → E →ₗ[𝔽] E := fun i => if i ∈ I then LinearMap.id else 0
  have e : mask E I = diagonal u := by
    apply LinearMap.ext
    intro x
    funext i
    change mask E I x i = u i (x i)
    by_cases hi : i ∈ I <;> simp [blockCut_mask, u, hi]
  rw [e, transpose_diagonal]
  apply LinearMap.ext
  intro f
  funext i
  apply LinearMap.ext
  intro x
  change f i (u i x) = mask (Dual 𝔽 E) I f i x
  by_cases hi : i ∈ I <;> simp [blockCut_mask, u, hi]

private theorem transpose_rank (A : (ι → E) →ₗ[𝔽] (ι → E)) :
    rk (blockTranspose A) = rk A := by
  let e := lsum 𝔽 (fun _ : ι => E) 𝔽 (M := 𝔽)
  change rk ((e.symm.toLinearMap.comp A.dualMap).comp e.toLinearMap) = rk A
  rw [rk_comp_surj _ (g := e.toLinearMap) e.surjective,
    rk_comp_inj _ (f := e.symm.toLinearMap) e.symm.injective]
  exact finrank_range_dualMap_eq_finrank_range A

private theorem transpose_corner (A : (ι → E) →ₗ[𝔽] (ι → E)) (I J : Finset ι) :
    rk ((mask (Dual 𝔽 E) J).comp ((blockTranspose A).comp (mask (Dual 𝔽 E) I))) =
      rk ((mask E I).comp (A.comp (mask E J))) := by
  rw [← transpose_rank ((mask E I).comp (A.comp (mask E J))), transpose_comp,
    transpose_comp, transpose_mask, transpose_mask, comp_assoc]

variable [FiniteDimensional 𝔽 E]

private theorem dual_preimage (v : Dual 𝔽 E →ₗ[𝔽] Dual 𝔽 E) :
    ∃ u : E →ₗ[𝔽] E, u.dualMap = v := by
  let e := evalEquiv 𝔽 E
  refine ⟨e.symm.toLinearMap.comp (v.dualMap.comp e.toLinearMap), ?_⟩
  apply LinearMap.ext
  intro f
  apply LinearMap.ext
  intro x
  change f (e.symm (v.dualMap (e x))) = v f x
  exact apply_evalEquiv_symm_apply 𝔽 E f (v.dualMap (e x))

/-- The transpose exchanges the two sides of a cut and preserves its rank. -/
theorem blockCut_opposite (A : (ι → E) →ₗ[𝔽] (ι → E)) (T : Finset ι)
    (hmax : ∀ J : Finset ι, rk ((mask E Jᶜ).comp (A.comp (mask E J))) ≤
      rk ((mask E Tᶜ).comp (A.comp (mask E T)))) :
    ∃ u : ι → E →ₗ[𝔽] E, rk ((mask E Tᶜ).comp ((A - diagonal u).comp (mask E Tᶜ))) ≤
      2 * rk ((mask E Tᶜ).comp (A.comp (mask E T))) := by
  have h (J : Finset ι) :
      rk ((mask (Dual 𝔽 E) Jᶜ).comp ((blockTranspose A).comp (mask (Dual 𝔽 E) J))) ≤
      rk ((mask (Dual 𝔽 E) Tᶜᶜ).comp ((blockTranspose A).comp (mask (Dual 𝔽 E) Tᶜ))) := by
    rw [transpose_corner, transpose_corner, compl_compl]
    simpa only [compl_compl] using hmax Jᶜ
  obtain ⟨v, hv⟩ := blockCut_corner (blockTranspose A) Tᶜ h
  choose u hu using fun i => dual_preimage (v i)
  have eq : blockTranspose (A - diagonal u) = blockTranspose A - diagonal v := by
    rw [map_sub, transpose_diagonal, funext hu]
  rw [← eq, transpose_corner, transpose_corner, compl_compl] at hv
  exact ⟨u, hv⟩

end PolylogExtractors.Amplify

end

/-! ## Block diagonal completion from cut ranks -/

section

namespace PolylogExtractors.Amplify
open LinearMap Six
local notation "𝔽" => ZMod 2

variable {ι E : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup E] [Module 𝔽 E]

private theorem four_corners (A : (ι → E) →ₗ[𝔽] (ι → E)) (T : Finset ι)
    (u v : ι → E →ₗ[𝔽] E) :
    A - diagonal (fun i => if i ∈ T then u i else v i) =
      ((mask E T).comp ((A - diagonal u).comp (mask E T)) +
        (mask E T).comp (A.comp (mask E Tᶜ))) +
      ((mask E Tᶜ).comp (A.comp (mask E T)) +
        (mask E Tᶜ).comp ((A - diagonal v).comp (mask E Tᶜ))) := by
  apply LinearMap.ext
  intro x
  have split : mask E T x + mask E Tᶜ x = x := by
    funext i
    by_cases hi : i ∈ T <;> simp [blockCut_mask, hi]
  have hA : A x = A (mask E T x) + A (mask E Tᶜ x) := by rw [← map_add, split]
  funext i
  have hd (w : ι → E →ₗ[𝔽] E) (y : ι → E) : diagonal w y i = w i (y i) := rfl
  simp only [LinearMap.add_apply, comp_apply, LinearMap.sub_apply, Pi.add_apply, Pi.sub_apply,
    blockCut_mask, hA, hd]
  by_cases hi : i ∈ T
  · simp [hi, sub_add_eq_add_sub]
  · simp [hi, add_sub_assoc]

/-- If every cut has binary rank at most r, changing only the diagonal
blocks can reduce the rank to at most 6r. -/
theorem completion [FiniteDimensional 𝔽 E] (A : (ι → E) →ₗ[𝔽] (ι → E)) (r : ℕ)
    (h : ∀ I : Finset ι, Six.rk ((mask E I).comp (A.comp (mask E Iᶜ))) ≤ r) :
    ∃ u : ι → E →ₗ[𝔽] E, Six.rk (A - diagonal u) ≤ 6 * r := by
  let cut := fun J : Finset ι => rk ((mask E Jᶜ).comp (A.comp (mask E J)))
  obtain ⟨T, _, hT⟩ := Finset.exists_max_image Finset.univ cut Finset.univ_nonempty
  have hmax (J : Finset ι) : cut J ≤ cut T := hT J (Finset.mem_univ _)
  obtain ⟨u, hu⟩ := blockCut_corner A T hmax
  obtain ⟨v, hv⟩ := blockCut_opposite A T hmax
  have ht : cut T ≤ r := by simpa only [compl_compl] using h Tᶜ
  refine ⟨fun i => if i ∈ T then u i else v i, ?_⟩
  rw [four_corners A T u v]
  refine (rk_add _ _).trans ((Nat.add_le_add
    ((rk_add _ _).trans (Nat.add_le_add hu (h T)))
    ((rk_add _ _).trans (Nat.add_le_add ht hv))).trans ?_)
  unfold cut at ht
  omega

end PolylogExtractors.Amplify

end

/-! ## An invertible block permutation close to a map that transports masks -/

section

namespace PolylogExtractors.Amplify
open LinearMap Module Six
local notation "𝔽" => ZMod 2

variable {ι E : Type} [AddCommGroup E] [Module 𝔽 E]

/-- Apply an automorphism on each input block and send its output to π i. -/
@[expose] def matched (π : Equiv.Perm ι) (U : ι → E ≃ₗ[𝔽] E) :
    (ι → E) →ₗ[𝔽] (ι → E) :=
  ((LinearEquiv.piCongrRight U).trans (LinearEquiv.funCongrLeft 𝔽 E π).symm).toLinearMap

theorem matched_apply (π : Equiv.Perm ι) (U : ι → E ≃ₗ[𝔽] E) (x : ι → E) (i : ι) :
    matched π U x (π i) = U i (x i) := by
  change U (π.symm (π i)) (x (π.symm (π i))) = _
  rw [π.symm_apply_apply]

variable [Fintype ι] [DecidableEq ι]

/-- Undo the permutation of outputs. On complementary inputs the error
of the mask identity is precisely the cut, up to this permutation. -/
private theorem cut_of_match [FiniteDimensional 𝔽 E]
    (P : (ι → E) ≃ₗ[𝔽] (ι → E)) (π : Equiv.Perm ι) (I : Finset ι) :
    rk ((mask E I).comp ((P.trans (LinearEquiv.funCongrLeft 𝔽 E π)).toLinearMap.comp
      (mask E Iᶜ))) ≤
    rk ((mask E (I.image π)).comp P.toLinearMap - P.toLinearMap.comp (mask E I)) := by
  let e := LinearEquiv.funCongrLeft 𝔽 E π
  let D := (mask E (I.image π)).comp P.toLinearMap - P.toLinearMap.comp (mask E I)
  have eq : (mask E I).comp ((P.trans e).toLinearMap.comp (mask E Iᶜ)) =
      e.toLinearMap.comp (D.comp (mask E Iᶜ)) := by
    apply LinearMap.ext
    intro x
    have hz : mask E I (mask E Iᶜ x) = 0 := by
      funext i
      by_cases hi : i ∈ I <;> simp [blockCut_mask, hi]
    funext i
    have hi : π i ∈ I.image π ↔ i ∈ I := by simp [Finset.mem_image, π.injective.eq_iff]
    change mask E I (e (P (mask E Iᶜ x))) i =
      (mask E (I.image π) (P (mask E Iᶜ x)) - P (mask E I (mask E Iᶜ x))) (π i)
    simp [hz, blockCut_mask, hi, e]
  rw [eq, rk_comp_inj _ (f := e.toLinearMap) e.injective]
  exact rk_comp_left D _

/-- The rank lost in completion is at most the rank of the error.
Repair of the diagonal therefore at most doubles the cost. -/
private theorem complete_invertible [FiniteDimensional 𝔽 E]
    (Q : (ι → E) ≃ₗ[𝔽] (ι → E)) (s : ℕ)
    (h : ∀ I : Finset ι, rk ((mask E I).comp (Q.toLinearMap.comp (mask E Iᶜ))) ≤ s) :
    ∃ U : ι → E ≃ₗ[𝔽] E,
      rk (Q.toLinearMap - diagonal (fun i => (U i).toLinearMap)) ≤ 12 * s := by
  obtain ⟨u, hu⟩ := completion Q.toLinearMap s h
  obtain ⟨U, hU⟩ := repair_diagonal u
  have deficit := rk_add (Q.toLinearMap - diagonal u) (diagonal u)
  rw [sub_add_cancel, rk, finrank_range_of_inj (f := Q.toLinearMap) Q.injective] at deficit
  refine ⟨U, ?_⟩
  rw [← sub_add_sub_cancel _ (diagonal u) _]
  refine (rk_add _ _).trans ?_
  omega

/-- Approximate transport of every mask forces P to lie within rank 1680r
of a single permutation of invertible blocks. -/
theorem matching (P : (ι → E) ≃ₗ[𝔽] (ι → E)) (r : ℕ) (hm : 0 < finrank 𝔽 E)
    (h : ∀ I : Finset ι, ∃ J,
      rk ((mask E J).comp P.toLinearMap - P.toLinearMap.comp (mask E I)) ≤ r) :
    ∃ (π : Equiv.Perm ι) (U : ι → E ≃ₗ[𝔽] E),
      rk (P.toLinearMap - matched π U) ≤ 1680 * r := by
  let : FiniteDimensional 𝔽 E := Module.finite_of_finrank_pos hm
  obtain ⟨π, hπ⟩ := matching_masks P r h
  let e := LinearEquiv.funCongrLeft 𝔽 E π
  obtain ⟨U, hU⟩ := complete_invertible (P.trans e) (140 * r)
    (fun I => (cut_of_match P π I).trans (hπ I))
  refine ⟨π, U, ?_⟩
  have he : e.toLinearMap.comp (matched π U) = diagonal (fun i => (U i).toLinearMap) :=
    LinearMap.ext fun x => funext fun i => matched_apply π U x i
  rw [← rk_comp_inj _ (f := e.toLinearMap) e.injective, comp_sub, he]
  exact hU.trans_eq (by omega)

end PolylogExtractors.Amplify

end

/-! ## Total cost of matching two scalar words -/

section

namespace PolylogExtractors.Amplify
open LinearMap Module Six
local notation "𝔽" => ZMod 2

variable {ι K E : Type} [Fintype ι] [Field K] [AddCommGroup E] [Module K E] [Module 𝔽 E]

/-- Undoing the output permutation leaves the individual defects on the diagonal. -/
theorem sum_mateCost_eq_rk [FiniteDimensional 𝔽 E]
    (π : Equiv.Perm ι) (U : ι → E ≃ₗ[𝔽] E) (x y : ι → K) :
    ∑ i, mateCost (U i) (x i) (y (π i)) =
      rk ((matched π U).comp (diagonal fun i => mateScalar E (x i)) -
        (diagonal fun i => mateScalar E (y i)).comp (matched π U)) := by
  let e := LinearEquiv.funCongrLeft 𝔽 E π
  let X := diagonal fun i => mateScalar E (x i)
  let Y := diagonal fun i => mateScalar E (y i)
  have eq : e.toLinearMap.comp ((matched π U).comp X - Y.comp (matched π U)) =
      diagonal (fun i => mateError (U i) (x i) (y (π i))) := by
    apply LinearMap.ext
    intro v
    funext i
    change matched π U (X v) (π i) - mateScalar E (y (π i)) (matched π U v (π i)) =
      U i (X v i) - mateScalar E (y (π i)) (U i (v i))
    rw [matched_apply, matched_apply]
  rw [← rk_comp_inj _ (f := e.toLinearMap) e.injective, eq]
  exact (rk_diagonal _).symm

/-- Each occurrence of the map contributes at most the rank of the change. -/
theorem rk_intertwine_change {V : Type} [AddCommGroup V] [Module 𝔽 V]
    [FiniteDimensional 𝔽 V] (P M X Y : V →ₗ[𝔽] V) :
    rk (M.comp X - Y.comp M) ≤ rk (Y.comp P - P.comp X) + 2 * rk (P - M) := by
  have eq : M.comp X - Y.comp M =
      Y.comp (P - M) - (P - M).comp X - (Y.comp P - P.comp X) := by
    rw [sub_right_comm (Y.comp (P - M)), comp_sub, sub_comp,
      sub_sub_sub_cancel_left, sub_sub_sub_cancel_left]
  rw [eq, add_comm, two_mul]
  exact (rk_sub _ _).trans (Nat.add_le_add
    ((rk_sub _ _).trans (Nat.add_le_add (rk_comp_right _ _) (rk_comp_left _ _))) le_rfl)

/-- One choice of permutation and block maps works for every qualifying pair of words. -/
theorem matching_mateCost [DecidableEq ι] (P : (ι → E) ≃ₗ[𝔽] (ι → E))
    (r r' : ℕ) (hm : 0 < finrank 𝔽 E)
    (h : ∀ I : Finset ι, ∃ J,
      rk ((mask E J).comp P.toLinearMap - P.toLinearMap.comp (mask E I)) ≤ r') :
    ∃ (π : Equiv.Perm ι) (U : ι → E ≃ₗ[𝔽] E), ∀ x y : ι → K,
      rk ((diagonal fun i => mateScalar E (y i)).comp P.toLinearMap -
        P.toLinearMap.comp (diagonal fun i => mateScalar E (x i))) ≤ r →
      ∑ i, mateCost (U i) (x i) (y (π i)) ≤ r + 2 * (1680 * r') := by
  let : FiniteDimensional 𝔽 E := Module.finite_of_finrank_pos hm
  obtain ⟨π, U, hu⟩ := matching P r' hm h
  refine ⟨π, U, fun x y hxy => ?_⟩
  rw [sum_mateCost_eq_rk]
  exact (rk_intertwine_change P.toLinearMap _ _ _).trans
    (Nat.add_le_add hxy (Nat.mul_le_mul_left 2 hu))

/-- The four-corner rank and mask bounds give the stated budget for each word. -/
theorem matching_mateCost_scaled [DecidableEq ι] (P : (ι → E) ≃ₗ[𝔽] (ι → E))
    (L : ℕ) (hm : 0 < finrank 𝔽 E)
    (h : ∀ I : Finset ι, ∃ J,
      rk ((mask E J).comp P.toLinearMap - P.toLinearMap.comp (mask E I)) ≤ 300 * L) :
    ∃ (π : Equiv.Perm ι) (U : ι → E ≃ₗ[𝔽] E), ∀ x y : ι → K,
      rk ((diagonal fun i => mateScalar E (y i)).comp P.toLinearMap -
        P.toLinearMap.comp (diagonal fun i => mateScalar E (x i))) ≤ 72 * L →
      ∑ i, mateCost (U i) (x i) (y (π i)) ≤ 1100000 * L := by
  obtain ⟨π, U, hu⟩ := matching_mateCost (K := K) P (72 * L) (300 * L) hm h
  exact ⟨π, U, fun x y hxy => (hu x y hxy).trans (by omega)⟩

/-- A coordinate at or above the threshold costs at least one thousandth of m. -/
theorem card_expensive_mul_le (π : Equiv.Perm ι) (U : ι → E ≃ₗ[𝔽] E) (x y : ι → K) (m : ℕ) :
    (Finset.univ.filter fun i => m ≤ 1000 * mateCost (U i) (x i) (y (π i))).card * m ≤
      1000 * ∑ i, mateCost (U i) (x i) (y (π i)) := by
  rw [Finset.mul_sum]
  refine (Finset.card_nsmul_le_sum _ (fun i => 1000 * mateCost (U i) (x i) (y (π i))) m
    (fun _ hi => (Finset.mem_filter.mp hi).2)).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.zero_le _

end PolylogExtractors.Amplify

end

/-! ## Recovering a single block matching from many scalar words -/

section

namespace PolylogExtractors.Amplify

open Classical Finset Module Six
local notation "𝔽" => ZMod 2

variable {ι K E Y : Type} [Fintype ι] [DecidableEq ι] [Field K]
  [AddCommGroup E] [Module K E] [Module 𝔽 E] {e μ L : ℕ}
  {U : Finset Y} {b : Y → ι → Word e} {B : Y → ι → K}

/-- The support comparison costs at most `288 * L`. Restoring the missing
input blocks costs at most another `10 * L`. -/
theorem scalar_words_mask_rank [FiniteDimensional 𝔽 E] (v : ι → Word e → K)
    (P : (ι → E) →ₗ[𝔽] (ι → E)) (he : 0 < e) (hμ : 10 * Fintype.card ι ≤ μ)
    (scale : e * L = μ * finrank 𝔽 E)
    (many : 2 ^ (e * Fintype.card ι) ≤
      (U.image fun y i => v i (b y i)).card * 2 ^ (9 * μ))
    (hr : ∀ y ∈ U, rk ((scales E (B y)).comp P -
      P.comp (scales E fun i => v i (b y i))) ≤ 72 * L) (I : Finset ι) :
    ∃ J, rk ((mask E J).comp P - P.comp (mask E I)) ≤ 298 * L := by
  obtain ⟨y, hy, y', hy', I', sub, hI, loss⟩ := scalar_words_differ_on v hμ many I
  let J := univ.filter fun i => B y i ≠ B y' i
  have hJ (i : ι) : i ∈ J ↔ B y i ≠ B y' i := by
    simp only [J, mem_filter, mem_univ, true_and]
  have hs := support_projector_rank hI hJ (hr y hy) (hr y' hy')
  have diff : rk (mask E I' - mask E I) ≤ 10 * L := by
    rw [rk_mask_sub, symmDiff_of_le (show I' ≤ I from sub)]
    apply Nat.le_of_mul_le_mul_right _ he
    rw [Nat.mul_right_comm, Nat.mul_assoc 10, Nat.mul_comm L, scale, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ loss
  refine ⟨J, ?_⟩
  rw [← sub_add_sub_cancel _ (P.comp (mask E I')) _, ← LinearMap.comp_sub]
  exact (rk_add _ _).trans ((Nat.add_le_add hs ((rk_comp_right P _).trans diff)).trans_eq
    (by omega))

omit [DecidableEq ι] in
/-- Fewer than one site in a thousand can have cost at least one
thousandth of the block dimension. -/
theorem few_expensive_sites (π : Equiv.Perm ι) (T : ι → E ≃ₗ[𝔽] E)
    (x y : ι → K) (hL : 0 < L) (budget : 10 ^ 14 * L ≤ Fintype.card ι * finrank 𝔽 E)
    (cost : ∑ i, mateCost (T i) (x i) (y (π i)) ≤ 1100000 * L) :
    1000 * (univ.filter fun i => finrank 𝔽 E ≤
      1000 * mateCost (T i) (x i) (y (π i))).card < Fintype.card ι := by
  have total := (card_expensive_mul_le π T x y (finrank 𝔽 E)).trans
    (Nat.mul_le_mul_left 1000 cost)
  refine Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le ?_ budget)
  rw [Nat.mul_assoc]
  refine lt_of_le_of_lt (Nat.mul_le_mul_left 1000 total) ?_
  rw [← Nat.mul_assoc 1000 1100000, ← Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (by decide) hL

/-- The permutation and block maps are independent of the word. Only
the set of expensive sites can vary with it. -/
theorem scalar_words_matching (v : ι → Word e → K) (P : (ι → E) ≃ₗ[𝔽] (ι → E))
    (he : 0 < e) (hμ : 10 * Fintype.card ι ≤ μ) (hm : 0 < finrank 𝔽 E)
    (hL : 0 < L) (scale : e * L = μ * finrank 𝔽 E)
    (budget : 10 ^ 14 * L ≤ Fintype.card ι * finrank 𝔽 E)
    (many : 2 ^ (e * Fintype.card ι) ≤
      (U.image fun y i => v i (b y i)).card * 2 ^ (9 * μ))
    (hr : ∀ y ∈ U, rk ((scales E (B y)).comp P.toLinearMap -
      P.toLinearMap.comp (scales E fun i => v i (b y i))) ≤ 72 * L) :
    ∃ (π : Equiv.Perm ι) (T : ι → E ≃ₗ[𝔽] E), ∀ y ∈ U,
      1000 * (univ.filter fun i => finrank 𝔽 E ≤
        1000 * mateCost (T i) (v i (b y i)) (B y (π i))).card < Fintype.card ι := by
  let : FiniteDimensional 𝔽 E := Module.finite_of_finrank_pos hm
  have masks := scalar_words_mask_rank v P.toLinearMap he hμ scale many hr
  obtain ⟨π, T, hT⟩ := matching_mateCost_scaled (K := K) P L hm fun I => by
    obtain ⟨J, hJ⟩ := masks I
    exact ⟨J, hJ.trans (Nat.mul_le_mul_right L (by decide))⟩
  refine ⟨π, T, fun y hy => ?_⟩
  exact few_expensive_sites π T (fun i => v i (b y i)) (B y) hL budget
    (hT (fun i => v i (b y i)) (B y) (hr y hy))

end PolylogExtractors.Amplify

end
