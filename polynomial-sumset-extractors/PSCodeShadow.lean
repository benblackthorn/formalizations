module

public import PSCodeData

/-! Counting one-element deletions by swaps and a sum of capped degrees. -/

public section
noncomputable section
open Classical Finset
namespace PolynomialSums

variable {m t l j : ℕ} {B : Finset (Finset (Fin m))} {E S D : Finset (Fin m)}

private def faceDegree (B : Finset (Finset (Fin m))) (D : Finset (Fin m)) : ℕ :=
  (B.filter fun S => D ∈ S.image S.erase).card

private def lightPoints (B : Finset (Finset (Fin m))) (l : ℕ) (S : Finset (Fin m)) :
    Finset (Fin m) :=
  S.filter fun x => faceDegree B (S.erase x) ≤ l

/-- The sets of j points missing from E among the members of B. -/
private def missingLayer (B : Finset (Finset (Fin m))) (E : Finset (Fin m)) (j : ℕ) :
    Finset (Finset (Fin m)) :=
  (B.image fun S => E \ S).filter fun P => P.card = j

private theorem outside_extension (hsmall : (E \ D).card ≤ l) (hheavy : l < faceDegree B D) :
    ∃ y ∉ E, insert y D ∈ B := by
  have hlt : ((E \ D).image fun y => insert y D).card < faceDegree B D :=
    lt_of_le_of_lt (card_image_le.trans hsmall) hheavy
  unfold faceDegree at hlt
  obtain ⟨Y, hY, hout⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hYB, hD⟩ := mem_filter.mp hY
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hD
  refine ⟨y, fun hyE => hout ?_, by rwa [insert_erase hy]⟩
  exact mem_image.mpr ⟨y, mem_sdiff.mpr ⟨hyE, notMem_erase _ _⟩, insert_erase hy⟩

private theorem next_layer_degree (hE : 3 * t < E.card) (hlt : l ≤ t) (hj : j < l)
    (hsize : (E \ S).card = j) (hfew : (lightPoints B l S).card < t) :
    t ≤ faceDegree (missingLayer B E (j + 1)) (E \ S) := by
  have hmany : t ≤ ((E ∩ S) \ lightPoints B l S).card := by
    have hparts := card_sdiff_add_card_inter E S
    have hdiff := le_card_sdiff (lightPoints B l S) (E ∩ S)
    omega
  unfold faceDegree
  refine hmany.trans (card_le_card_of_injOn (fun x => insert x (E \ S)) ?_ ?_)
  · intro x hx
    obtain ⟨hES, hnotLight⟩ := mem_sdiff.mp hx
    obtain ⟨hxE, hxS⟩ := mem_inter.mp hES
    have hheavy : l < faceDegree B (S.erase x) :=
      lt_of_not_ge fun h => hnotLight (mem_filter.mpr ⟨hxS, h⟩)
    have hnew : x ∉ E \ S := fun h => (mem_sdiff.mp h).2 hxS
    have hcard : (insert x (E \ S)).card = j + 1 := by rw [card_insert_of_notMem hnew, hsize]
    have hsmall : (E \ S.erase x).card ≤ l := by
      rw [sdiff_erase hxE, hcard]
      exact hj
    obtain ⟨y, hy, hswap⟩ := outside_extension hsmall hheavy
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_, hcard⟩, ?_⟩
    · exact mem_image.mpr ⟨_, hswap, by rw [sdiff_insert_of_notMem hy, sdiff_erase hxE]⟩
    · exact mem_image.mpr ⟨x, mem_insert_self _ _, erase_insert hnew⟩
  · intro x hx y _ heq
    have hxS := (mem_inter.mp (mem_sdiff.mp hx).1).2
    exact (insert_inj (fun h => (mem_sdiff.mp h).2 hxS)).mp heq

/-- Each set of j missing points has at least t successors, each with at most l parents. -/
private theorem layer_step (hE : 3 * t < E.card) (hlt : l ≤ t) (hj : j < l)
    (hfew : ∀ S ∈ B, (lightPoints B l S).card < t) :
    (missingLayer B E j).card * t ≤ (missingLayer B E (j + 1)).card * l := by
  let U := missingLayer B E j
  let W := missingLayer B E (j + 1)
  calc
    U.card * t = ∑ _ ∈ U, t := by simp
    _ ≤ ∑ P ∈ U, faceDegree W P := by
      refine sum_le_sum fun P hP => ?_
      obtain ⟨himage, hcard⟩ := mem_filter.mp hP
      obtain ⟨S, hS, rfl⟩ := mem_image.mp himage
      exact next_layer_degree hE hlt hj hcard (hfew S hS)
    _ = ∑ Q ∈ W, (U.filter fun P => P ∈ Q.image Q.erase).card := by
      simp only [faceDegree, card_filter]
      rw [sum_comm]
    _ ≤ ∑ _ ∈ W, l := by
      refine sum_le_sum fun Q hQ => ?_
      rw [filter_mem_eq_inter]
      have hcard : Q.card = j + 1 := (mem_filter.mp hQ).2
      exact (card_le_card inter_subset_right).trans (card_image_le.trans (hcard.le.trans hj))
    _ = W.card * l := by simp

private theorem exists_light_edge (hne : B.Nonempty) (hlt : l ≤ t)
    (hsmall : B.card * l ^ l < t ^ l) (hsize : ∀ S ∈ B, 3 * t < S.card) :
    ∃ S ∈ B, t ≤ (lightPoints B l S).card := by
  by_contra! hfew
  obtain ⟨E, hE⟩ := hne
  have growth (j : ℕ) (hj : j ≤ l) : t ^ j ≤ (missingLayer B E j).card * l ^ j := by
    induction j with
    | zero =>
      rw [pow_zero, pow_zero, mul_one]
      exact card_pos.mpr ⟨E \ E, mem_filter.mpr ⟨mem_image_of_mem _ hE, by simp⟩⟩
    | succ j ih =>
      rw [pow_succ, pow_succ' l, ← mul_assoc]
      refine (Nat.mul_le_mul_right t (ih (Nat.le_of_succ_le hj))).trans ?_
      rw [mul_right_comm]
      exact Nat.mul_le_mul_right _ (layer_step (hsize E hE) hlt hj hfew)
  have hbound : (missingLayer B E l).card ≤ B.card :=
    (card_filter_le _ _).trans card_image_le
  exact hsmall.not_ge ((growth l le_rfl).trans (Nat.mul_le_mul_right _ hbound))

private theorem capped_degree_erase (hS : S ∈ B) (l : ℕ) (D : Finset (Fin m)) :
    min l (faceDegree (B.erase S) D) + (if D ∈ (lightPoints B l S).image S.erase then 1 else 0)
      ≤ min l (faceDegree B D) := by
  split
  next hD =>
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hD
    obtain ⟨hxS, hxdeg⟩ := mem_filter.mp hx
    have hmem : S ∈ B.filter fun Y => S.erase x ∈ Y.image Y.erase :=
      mem_filter.mpr ⟨hS, mem_image_of_mem _ hxS⟩
    rw [min_eq_right hxdeg]
    refine (Nat.add_le_add_right (min_le_right _ _) 1).trans_eq ?_
    unfold faceDegree
    rw [filter_erase, card_erase_add_one hmem]
  next =>
    rw [add_zero]
    exact min_le_min le_rfl (card_le_card (filter_subset_filter _ (erase_subset _ _)))

/-- Removing S costs one unit of the capped sum for each face of S of degree at most l. -/
private theorem capped_sum_erase (hS : S ∈ B) (l : ℕ) :
    (∑ D ∈ codeFaces m (B.erase S), min l (faceDegree (B.erase S) D)) +
      (lightPoints B l S).card ≤ ∑ D ∈ codeFaces m B, min l (faceDegree B D) := by
  let L := (lightPoints B l S).image S.erase
  have hsub : lightPoints B l S ⊆ S := filter_subset _ _
  have hL : L ⊆ codeFaces m B :=
    (image_mono S.erase hsub).trans (subset_biUnion_of_mem (fun Y => Y.image Y.erase) hS)
  have hcount : (lightPoints B l S).card =
      ∑ D ∈ codeFaces m B, if D ∈ L then 1 else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hL, sum_const, smul_eq_mul, mul_one]
    exact (card_image_of_injOn (S.erase_injOn.mono hsub)).symm
  have hfaces : codeFaces m (B.erase S) ⊆ codeFaces m B :=
    biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _)
  rw [hcount]
  refine (Nat.add_le_add_right (sum_le_sum_of_subset hfaces) _).trans ?_
  rw [← sum_add_distrib]
  exact sum_le_sum fun D _ => capped_degree_erase hS l D

private theorem card_mul_le_capped_sum (hlt : l ≤ t) (hsmall : B.card * l ^ l < t ^ l)
    (hsize : ∀ S ∈ B, 3 * t < S.card) :
    B.card * t ≤ ∑ D ∈ codeFaces m B, min l (faceDegree B D) := by
  induction B using Finset.eraseInduction with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨S, hS, hlight⟩ := exists_light_edge hne hlt hsmall hsize
    have hsub : B.erase S ⊆ B := erase_subset _ _
    have hsmaller := lt_of_le_of_lt (Nat.mul_le_mul_right _ (card_le_card hsub)) hsmall
    have hbound := ih S hS hsmaller fun Y hY => hsize Y (hsub hY)
    rw [← card_erase_add_one hS, add_mul, one_mul]
    exact (Nat.add_le_add hbound hlight).trans (capped_sum_erase hS l)

/-- A small family of sets larger than 3t has at least t / l distinct faces per set
on average, even when the sets have different sizes. -/
theorem code_shadow : CodeShadow := by
  intro m t l _ hlt B hsmall hsize
  calc
    B.card * t ≤ ∑ D ∈ codeFaces m B, min l (faceDegree B D) :=
      card_mul_le_capped_sum hlt hsmall hsize
    _ ≤ ∑ _ ∈ codeFaces m B, l := sum_le_sum fun _ _ => min_le_left _ _
    _ = l * (codeFaces m B).card := by rw [sum_const, smul_eq_mul, mul_comm]

end PolynomialSums
