module

public import Mathlib.Logic.Equiv.Fintype
public import PEChamberMass
import PEAlmostBilinear

public section
noncomputable section

/-! # Matching the blocks of an approximate Boolean ring map -/

section

namespace PolylogExtractors.Amplify

open Finset
open scoped symmDiff

variable {ι : Type} [DecidableEq ι]

namespace Almost

private theorem empty_image (L : Finset ι → Finset ι)
    (hL : ∀ I K, L (I ∆ K) = L I ∆ L K) : L ∅ = ∅ := by
  have e := hL ∅ ∅
  rw [symmDiff_self, symmDiff_self] at e
  exact e

private theorem singleton_witness (L : Finset ι → Finset ι)
    (hL : ∀ I K, L (I ∆ K) = L I ∆ L K) {M : Finset ι} {j : ι} (hj : j ∈ L M) :
    ∃ i ∈ M, j ∈ L {i} := by
  induction M using Finset.induction_on with
  | empty => simp [empty_image L hL] at hj
  | @insert i M hi ih =>
    have e : insert i M = {i} ∆ M := by
      rw [Finset.symmDiff_eq_union (disjoint_singleton_left.mpr hi), singleton_union]
    rw [e, hL] at hj
    rcases mem_union.mp (symmDiff_subset_union hj) with h | h
    · exact ⟨i, mem_insert_self _ _, h⟩
    obtain ⟨a, ha, hja⟩ := ih h
    exact ⟨a, mem_insert_of_mem ha, hja⟩

variable [Fintype ι]

/-- A row seeing a missing input must violate the product identity somewhere. -/
private theorem missing_image (L : Finset ι → Finset ι)
    (hL : ∀ I K, L (I ∆ K) = L I ∆ L K) (S : Finset ι)
    (hs : ∀ i j, (∀ I, j ∈ L I ↔ i ∈ I) → i ∈ S) :
    L (univ \ S) ⊆ univ.biUnion fun I => univ.biUnion (defect L I) := by
  intro j hj
  obtain ⟨i, hi, hji⟩ := singleton_witness L hL hj
  by_contra bad
  apply (mem_sdiff.mp hi).2
  apply hs i j
  intro I
  have agree : j ∈ L ({i} ∩ I) ↔ j ∈ L {i} ∩ L I := by
    have h : j ∉ defect L {i} I := fun he =>
      bad (mem_biUnion.mpr ⟨{i}, mem_univ _, mem_biUnion.mpr ⟨I, mem_univ _, he⟩⟩)
    rw [defect, mem_symmDiff] at h
    exact ⟨fun a => by_contra fun b => h (.inl ⟨a, b⟩),
      fun b => by_contra fun a => h (.inr ⟨b, a⟩)⟩
  rw [mem_inter, and_iff_right hji] at agree
  rw [← agree]
  by_cases h : i ∈ I
  · rw [singleton_inter_of_mem h]
    exact iff_of_true hji h
  · rw [singleton_inter_of_notMem h, empty_image L hL]
    exact iff_of_false (notMem_empty _) h

/-- Choose one copy of each represented coordinate and extend the injection. -/
private theorem complete (L : Finset ι → Finset ι) (S : Finset ι)
    (hs : ∀ i : S, ∃ j, ∀ I, j ∈ L I ↔ i.val ∈ I) :
    ∃ π : Equiv.Perm ι, ∀ I, (L I ∆ I.image π).card ≤ (univ \ S).card := by
  choose f hf using hs
  have inj : Function.Injective f := by
    intro a b e
    have h : f a ∈ L {a.val} := (hf a _).mpr (mem_singleton_self _)
    rw [e, hf b, mem_singleton] at h
    exact Subtype.ext h.symm
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair (fun i : S => i.val) f
    Subtype.val_injective inj
  refine ⟨π, fun I => ?_⟩
  have sub : L I ∆ I.image π ⊆ univ \ S.image π := by
    intro j hj
    refine mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    have e : π i ∈ L I ↔ i ∈ I := by
      rw [show π i = f ⟨i, hi⟩ from hπ ⟨i, hi⟩, hf]
    have k : π i ∈ I.image π ↔ i ∈ I := by simp [mem_image, π.injective.eq_iff]
    simp [mem_symmDiff, e, k] at hj
  refine (card_le_card sub).trans_eq ?_
  rw [card_sdiff_of_subset (subset_univ _), card_sdiff_of_subset (subset_univ _),
    card_image_of_injective _ π.injective]

end Almost

open Almost

variable [Fintype ι]

/-- Uniform set matching. Symmetric difference measures distance.
The scaled formulation also covers zero block size. -/
theorem set_matching (J : Finset ι → Finset ι) {m r : ℕ}
    (hsize : ∀ I : Finset ι, I.card * m ≤ (J I).card * m + r)
    (hadd : ∀ I K, (J (I ∆ K) ∆ (J I ∆ J K)).card * m ≤ 3 * r)
    (hmul : ∀ I K, (J (I ∩ K) ∆ (J I ∩ J K)).card * m ≤ 3 * r) :
    ∃ π : Equiv.Perm ι, ∀ I, (J I ∆ I.image π).card * m ≤ 139 * r := by
  obtain ⟨L, hL, h⟩ := linear_approx J hadd
  let S := univ.filter fun i => ∃ j, ∀ I, j ∈ L I ↔ i ∈ I
  let M := univ \ S
  have sub := missing_image L hL S fun i j e => mem_filter.mpr ⟨mem_univ i, j, e⟩
  have lm : (L M).card * m ≤ 120 * r :=
    (Nat.mul_le_mul_right m (card_le_card sub)).trans (bad_rows J L hL h hmul)
  have bound : M.card * m ≤ 130 * r := by
    have c : (J M).card ≤ (J M ∆ L M).card + (L M).card :=
      card_le_card_sdiff_add_card.trans (Nat.add_le_add_right
        (card_le_card symmDiff_subset_sdiff) _)
    have d := Nat.mul_le_mul_right m c
    rw [Nat.add_mul] at d
    have a := h M
    have b := hsize M
    omega
  obtain ⟨π, hπ⟩ := complete L S fun i => (mem_filter.mp i.property).2
  refine ⟨π, fun I => ?_⟩
  have e := Nat.mul_le_mul_right m (triangle (J I) (L I) (I.image π))
  rw [Nat.add_mul] at e
  have a := h I
  have b := (Nat.mul_le_mul_right m (hπ I)).trans bound
  omega

end PolylogExtractors.Amplify

end

/-! ## From approximate mask identities to a permutation of blocks -/

section

namespace PolylogExtractors.Amplify
open LinearMap Module Six
open scoped symmDiff
local notation "𝔽" => ZMod 2

variable {ι E : Type} [DecidableEq ι] [AddCommGroup E] [Module 𝔽 E]

theorem mask_symmDiff (I K : Finset ι) :
    mask E (I ∆ K) = mask E I - mask E K := by
  apply LinearMap.ext
  intro x
  funext i
  by_cases h : i ∈ I <;> by_cases k : i ∈ K <;>
    simp [blockCut_mask, Finset.mem_symmDiff, h, k, ZModModule.neg_eq_self]

theorem mask_inter (I K : Finset ι) :
    mask E (I ∩ K) = (mask E I).comp (mask E K) := by
  apply LinearMap.ext
  intro x
  funext i
  by_cases h : i ∈ I <;> simp [blockCut_mask, h]

theorem mask_eq_diagonal (I : Finset ι) :
    mask E I = diagonal (fun i => if i ∈ I then (LinearMap.id : E →ₗ[𝔽] E) else 0) := by
  apply LinearMap.ext
  intro x
  funext i
  change mask E I x i = (if i ∈ I then (LinearMap.id : E →ₗ[𝔽] E) else 0) (x i)
  by_cases hi : i ∈ I <;> simp [blockCut_mask, hi]

variable [Fintype ι] [FiniteDimensional 𝔽 E]

theorem rk_mask (I : Finset ι) : rk (mask E I) = I.card * finrank 𝔽 E := by
  let u : ι → E →ₗ[𝔽] E := fun i => if i ∈ I then LinearMap.id else 0
  have e : mask E I = diagonal u := mask_eq_diagonal I
  have cost (i : ι) : rk (u i) = if i ∈ I then finrank 𝔽 E else 0 := by
    unfold u
    by_cases hi : i ∈ I
    · rw [ite_eq_left hi, ite_eq_left hi, rk, range_id, finrank_top]
    · rw [ite_eq_right hi, ite_eq_right hi, rk, range_zero, finrank_bot]
  rw [e, rk_diagonal]
  simp_rw [cost]
  rw [Finset.sum_ite_mem_eq I (fun _ => finrank 𝔽 E), Finset.sum_const, smul_eq_mul]

/-- The rank distance of two masks counts the blocks where they differ. -/
theorem rk_mask_sub (I K : Finset ι) :
    rk (mask E I - mask E K) = (I ∆ K).card * finrank 𝔽 E := by
  rw [← mask_symmDiff, rk_mask]

variable (P : (ι → E) ≃ₗ[𝔽] (ι → E))

private theorem compare_masks (I A B : Finset ι) :
    (A ∆ B).card * finrank 𝔽 E ≤
      rk ((mask E A).comp P.toLinearMap - P.toLinearMap.comp (mask E I)) +
      rk ((mask E B).comp P.toLinearMap - P.toLinearMap.comp (mask E I)) := by
  rw [← rk_mask_sub, ← rk_comp_surj _ (g := P.toLinearMap) P.surjective, sub_comp,
    ← sub_sub_sub_cancel_right _ _ (P.toLinearMap.comp (mask E I))]
  exact rk_sub _ _

/-- Choose a single permutation that works for all input masks. -/
theorem matching_masks (r : ℕ) (h : ∀ I : Finset ι, ∃ J,
    rk ((mask E J).comp P.toLinearMap - P.toLinearMap.comp (mask E I)) ≤ r) :
    ∃ π : Equiv.Perm ι, ∀ I : Finset ι,
      rk ((mask E (I.image π)).comp P.toLinearMap - P.toLinearMap.comp (mask E I)) ≤ 140 * r := by
  choose J hJ using h
  let F := P.toLinearMap
  have size (I : Finset ι) : I.card * finrank 𝔽 E ≤ (J I).card * finrank 𝔽 E + r := by
    have a := (rk_le_add_sub ((mask E (J I)).comp F) (F.comp (mask E I))).trans
      (Nat.add_le_add le_rfl (hJ I))
    rw [rk_comp_inj _ (f := F) P.injective, rk_comp_surj _ (g := F) P.surjective,
      rk_mask, rk_mask] at a
    exact a
  have compare (I B : Finset ι)
      (hb : rk ((mask E B).comp F - F.comp (mask E I)) ≤ r + r) :
      (J I ∆ B).card * finrank 𝔽 E ≤ 3 * r :=
    (compare_masks P I (J I) B).trans ((Nat.add_le_add (hJ I) hb).trans_eq (by omega))
  have hadd (I K : Finset ι) :
      (J (I ∆ K) ∆ (J I ∆ J K)).card * finrank 𝔽 E ≤ 3 * r := by
    apply compare
    rw [mask_symmDiff, mask_symmDiff, sub_comp, comp_sub, sub_sub_sub_comm]
    exact (rk_sub _ _).trans (Nat.add_le_add (hJ I) (hJ K))
  have hmul (I K : Finset ι) :
      (J (I ∩ K) ∆ (J I ∩ J K)).card * finrank 𝔽 E ≤ 3 * r := by
    apply compare
    rw [mask_inter, mask_inter, comp_assoc,
      ← sub_add_sub_cancel _ ((mask E (J I)).comp (F.comp (mask E K))) _,
      ← comp_sub, ← comp_assoc, ← comp_assoc, ← sub_comp]
    exact (rk_add _ _).trans (Nat.add_le_add
      ((rk_comp_right _ _).trans (hJ K)) ((rk_comp_left _ _).trans (hJ I)))
  obtain ⟨π, hπ⟩ := set_matching J size hadd hmul
  refine ⟨π, fun I => ?_⟩
  have d := hπ I
  rw [symmDiff_comm, ← rk_mask_sub, ← rk_comp_surj _ (g := F) P.surjective, sub_comp] at d
  rw [← sub_add_sub_cancel _ ((mask E (J I)).comp F) _]
  exact (rk_add _ _).trans ((Nat.add_le_add d (hJ I)).trans_eq (by omega))

end PolylogExtractors.Amplify

end

/-! ## Completing the input corner of a maximal cut -/

section

namespace PolylogExtractors.Amplify
open LinearMap Six
local notation "𝔽" => ZMod 2

variable {ι E W : Type} [AddCommGroup E] [Module 𝔽 E] [AddCommGroup W] [Module 𝔽 W]

private theorem section_on_image (f : W →ₗ[𝔽] E) :
    ∃ g : E →ₗ[𝔽] W, ∀ x, f (g (f x)) = f x := by
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g, hg⟩ := s.exists_extend
  refine ⟨g, fun x => ?_⟩
  have he : g (f x) = s (f.rangeRestrict x) := LinearMap.ext_iff.mp hg (f.rangeRestrict x)
  rw [he]
  exact congrArg Subtype.val (LinearMap.ext_iff.mp hs (f.rangeRestrict x))

/-- On the allowed inputs L, subtract a diagonal map so that each output
block can be realized with the corresponding input block zero. -/
private theorem remove_input (A : (ι → E) →ₗ[𝔽] (ι → E)) (L : W →ₗ[𝔽] (ι → E)) :
    ∃ u : ι → E →ₗ[𝔽] E, ∀ i x, ∃ y, L y i = 0 ∧
      A (L y) i = (A - diagonal u) (L x) i := by
  have sec (i : ι) : ∃ g : E →ₗ[𝔽] W, ∀ x, L (g (L x i)) i = L x i :=
    section_on_image ((proj i).comp L)
  choose g hg using sec
  refine ⟨fun i => (proj i).comp (A.comp (L.comp (g i))), fun i x => ?_⟩
  refine ⟨x - g i (L x i), ?_, ?_⟩
  · rw [map_sub, Pi.sub_apply, hg, sub_self]
  · rw [map_sub, map_sub, Pi.sub_apply]
    rfl

variable [Fintype ι] [DecidableEq ι]

/-- Moving i across the cut exposes the residual at i. The other output
blocks still vanish on the kernel of the original cut. -/
private theorem residual_range (A : (ι → E) →ₗ[𝔽] (ι → E)) (T : Finset ι)
    (L H : W →ₗ[𝔽] (ι → E)) (hL : ∀ x, mask E T (L x) = L x)
    (hA : ∀ x, mask E Tᶜ (A (L x)) = 0) {i : ι} (hi : i ∈ T)
    (h : ∀ x, ∃ y, L y i = 0 ∧ A (L y) i = H x i) :
    range ((mask E {i}).comp H) ≤
      range ((mask E (T.erase i)ᶜ).comp (A.comp (mask E (T.erase i)))) ⊓ ker (mask E Tᶜ) := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hy, he⟩ := h x
  have keep : mask E (T.erase i) (L y) = L y := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [blockCut_mask, hy]
    · simpa [blockCut_mask, hj] using congrFun (hL y) j
  constructor
  · refine ⟨L y, ?_⟩
    simp only [comp_apply, keep]
    funext j
    by_cases hj : j = i
    · subst j
      simp [blockCut_mask, he]
    · simpa [blockCut_mask, hj] using congrFun (hA y) j
  · change mask E Tᶜ (mask E {i} (H x)) = 0
    funext j
    by_cases hj : j = i
    · subst j
      simp [blockCut_mask, hi]
    · simp [blockCut_mask, hj]

variable [FiniteDimensional 𝔽 E]

private theorem residual_cost (A : (ι → E) →ₗ[𝔽] (ι → E)) (T : Finset ι)
    (G : W →ₗ[𝔽] (ι → E)) (i : ι)
    (h : range G ≤
      range ((mask E (T.erase i)ᶜ).comp (A.comp (mask E (T.erase i)))) ⊓ ker (mask E Tᶜ)) :
    rk G + rk (((mask E Tᶜ).comp A).comp (mask E (T.erase i))) ≤
      rk ((mask E (T.erase i)ᶜ).comp (A.comp (mask E (T.erase i)))) := by
  let D := (mask E (T.erase i)ᶜ).comp (A.comp (mask E (T.erase i)))
  have eq : ((mask E Tᶜ).comp A).comp (mask E (T.erase i)) = (mask E Tᶜ).comp D := by
    apply LinearMap.ext
    intro x
    funext j
    by_cases hj : j ∈ T <;> simp [D, blockCut_mask, hj]
  rw [eq, add_comm, rk, range_comp]
  exact (Nat.add_le_add_left (Submodule.finrank_mono h) _).trans_eq
    (Six.left_eq (mask E Tᶜ) (range D))

/-- For a cut of maximum rank with input set T, complete the T by T corner
at a cost of at most twice that rank. -/
theorem blockCut_corner (A : (ι → E) →ₗ[𝔽] (ι → E)) (T : Finset ι)
    (hmax : ∀ J : Finset ι, rk ((mask E Jᶜ).comp (A.comp (mask E J))) ≤
      rk ((mask E Tᶜ).comp (A.comp (mask E T)))) :
    ∃ u : ι → E →ₗ[𝔽] E, rk ((mask E T).comp ((A - diagonal u).comp (mask E T))) ≤
      2 * rk ((mask E Tᶜ).comp (A.comp (mask E T))) := by
  let B := (mask E Tᶜ).comp A
  let C := B.comp (mask E T)
  let L := (mask E T).comp (ker C).subtype
  have hL (x : ker C) : mask E T (L x) = L x := blockCut_nested (Finset.Subset.refl T) x.val
  have hA (x : ker C) : mask E Tᶜ (A (L x)) = 0 := x.property
  obtain ⟨u, hu⟩ := remove_input A L
  let H := (A - diagonal u).comp L
  have cost : rk ((mask E T).comp H) ≤ rk C := by
    apply blockCut_accumulate B H T
    intro i hi
    exact (residual_cost A T _ i (residual_range A T L H hL hA hi (hu i))).trans
      (hmax (T.erase i))
  refine ⟨u, (left_bound _ C).trans ?_⟩
  rw [two_mul]
  refine Nat.add_le_add le_rfl ?_
  rw [left, ← Submodule.range_subtype (ker C), ← range_comp]
  exact cost

end PolylogExtractors.Amplify

end
