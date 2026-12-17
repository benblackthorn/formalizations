module

public import PSSelect
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Bounds

/-! Successive choices of independent evaluations and a count of low-rank sublists. -/

public section
noncomputable section
open Classical
open Finset
namespace PolynomialSums

variable {L B R k q : ℕ}

private abbrev History (α : Type) (i : Fin L) := ↥(Iio i) → α

private abbrev Choices (α : Type) (L : ℕ) := (i : Fin L) → History α i → Finset α

section Paths
variable {α : Type} [Fintype α]

private def past (X : Fin L → α) (i : Fin L) : History α i := fun j => X j.val

private def paths (A : Choices α L) : Finset (Fin L → α) :=
  univ.filter fun X => ∀ i, X i ∈ A i (past X i)

private lemma mem_paths {A : Choices α L} {X : Fin L → α} :
    X ∈ paths A ↔ ∀ i, X i ∈ A i (past X i) :=
  mem_filter.trans (and_iff_right (mem_univ _))

-- Decode the indices in order, so each new index uses the choices for its own prefix.
private lemma paths_lower (A : Choices α L) (hA : ∀ i x, (A i x).card = B) :
    B ^ L ≤ (paths A).card := by
  let e (i : Fin L) (x : History α i) := (equivFinOfCardEq (hA i x)).symm
  let step (w : Fin L → Fin B) (i : Fin L) (p : ∀ j : Fin L, j < i → α) : α :=
    (e i (fun j => p j.val (mem_Iio.mp j.property)) (w i)).val
  let decode (w : Fin L → Fin B) := wellFounded_lt.fix (C := fun _ => α) (step w)
  have eq (w : Fin L → Fin B) (i : Fin L) :
      decode w i = (e i (past (decode w) i) (w i)).val := by
    exact wellFounded_lt.fix_eq (step w) i
  have good (w : Fin L → Fin B) : decode w ∈ paths A := by
    apply mem_paths.mpr
    intro i
    exact (eq w i).symm ▸ (e i (past (decode w) i) (w i)).property
  have inj : Function.Injective decode := by
    intro v w hvw
    funext i
    apply (e i (past (decode w) i)).injective
    apply Subtype.ext
    have hv := eq v i
    rw [hvw] at hv
    exact hv.symm.trans (eq w i)
  simpa using card_le_card_of_injOn (s := univ) (t := paths A) decode
    (fun w _ => good w) inj.injOn

-- For an upper bound, two equal codes force the same prefix at every step.
private lemma paths_upper (A : Choices α L) (b : Fin L → ℕ)
    (hA : ∀ i x, (A i x).card ≤ b i) : (paths A).card ≤ ∏ i, b i := by
  have emb (i : Fin L) (x : History α i) : Nonempty (↥(A i x) ↪ Fin (b i)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hA i x)
  let e (i : Fin L) (x : History α i) := Classical.choice (emb i x)
  let code (X : ↥(paths A)) (i : Fin L) : Fin (b i) :=
    e i (past X.val i) ⟨X.val i, mem_paths.mp X.property i⟩
  have unique (i : Fin L) (x y : History α i) (v : ↥(A i x)) (w : ↥(A i y))
      (h : e i x v = e i y w) (hxy : x = y) : v.val = w.val := by
    subst y
    exact congrArg Subtype.val ((e i x).injective h)
  have inj : Function.Injective code := by
    intro X Y h
    apply Subtype.ext
    funext i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have hp : past X.val i = past Y.val i :=
        funext fun j => ih j.val (mem_Iio.mp j.property)
      exact unique i _ _ ⟨_, mem_paths.mp X.property i⟩ ⟨_, mem_paths.mp Y.property i⟩
        (congrFun h i) hp
  simpa only [Fintype.card_coe, Fintype.card_pi, Fintype.card_fin] using
    Fintype.card_le_of_injective code inj

end Paths

section Independence
variable {α E : Type} [AddCommGroup E] [Module F E]

private lemma independent_of_previous (v : Fin L → E) (I : Finset (Fin L))
    (hv : ∀ i ∈ I, v i ∉ Submodule.span F (v '' {j | j ∈ I ∧ j < i})) :
    LinearIndepOn F v (I : Set (Fin L)) := by
  induction I using Finset.induction_on_max with
  | empty => simpa only [coe_empty] using linearIndepOn_empty F v
  | insert i I hi ih =>
    have hi' : i ∉ (I : Set (Fin L)) := fun h => (lt_irrefl i) (hi i h)
    rw [coe_insert]
    apply (linearIndepOn_insert (K := F) (f := v) hi').mpr
    constructor
    · apply ih
      intro j hj hjv
      apply hv j (mem_insert_of_mem hj)
      refine Submodule.span_mono ?_ hjv
      exact Set.image_mono (fun _ h => ⟨mem_insert_of_mem h.1, h.2⟩)
    · intro hiv
      apply hv i (mem_insert_self _ _)
      refine Submodule.span_mono ?_ hiv
      exact Set.image_mono (fun j h => ⟨mem_insert_of_mem h, hi j h⟩)

variable [Module.Finite F E]

private lemma few_in_span (S : Finset α) (f : α → E)
    (h : ∀ T ⊆ S, B ≤ T.card → L ≤ spanDim (f '' (T : Set α)))
    (W : Submodule F E) (hW : Module.finrank F W < L) :
    (S.filter fun x => f x ∈ W).card < B := by
  by_contra! hB
  apply (not_le.mpr hW)
  refine (h _ (filter_subset _ _) hB).trans (Submodule.finrank_mono ?_)
  apply Submodule.span_le.mpr
  rintro _ ⟨x, hx, rfl⟩
  exact (mem_filter.mp hx).2

private lemma independent_choices [Fintype α] (f : α → E)
    (S : Finset α) (hS : 2 * B ≤ S.card)
    (h : ∀ T ⊆ S, B ≤ T.card → L ≤ spanDim (f '' (T : Set α))) :
    ∃ A : Choices α L, (∀ i x, (A i x).card = B) ∧
      ∀ X ∈ paths A, (∀ i, X i ∈ S) ∧ LinearIndependent F (fun i => f (X i)) := by
  have step (i : Fin L) (x : History α i) :
      ∃ D ⊆ S.filter (fun y => f y ∉ Submodule.span F (Set.range (f ∘ x))), D.card = B := by
    let W := Submodule.span F (Set.range (f ∘ x))
    have hW : Module.finrank F W < L :=
      (finrank_range_le_card (R := F) (f ∘ x)).trans_lt (by
        rw [Fintype.card_coe, Fin.card_Iio]
        exact i.isLt)
    have hbad := few_in_span S f h W hW
    have hsum := card_filter_add_card_filter_not (s := S) (fun y => f y ∈ W)
    apply exists_subset_card_eq
    change B ≤ (S.filter fun y => f y ∉ W).card
    omega
  choose A ha haB using step
  refine ⟨A, haB, ?_⟩
  intro X hX
  have hx (i : Fin L) := mem_filter.mp (ha i _ (mem_paths.mp hX i))
  refine ⟨fun i => (hx i).1, linearIndepOn_univ_iff.mp ?_⟩
  rw [← coe_univ]
  apply independent_of_previous
  intro i _ hi
  apply (hx i).2
  refine Submodule.span_mono ?_ hi
  rintro _ ⟨j, hj, rfl⟩
  exact ⟨⟨j, mem_Iio.mpr hj.2⟩, rfl⟩

end Independence

section Dependence
variable {E : Type} [AddCommGroup E] [Module F E] [Module.Finite F E]

private lemma free_positions (v : Fin L → E) (I : Finset (Fin L)) :
    (I.filter fun i => v i ∉ Submodule.span F (v '' {j | j ∈ I ∧ j < i})).card ≤
      spanDim (v '' (I : Set (Fin L))) := by
  let D := I.filter fun i => v i ∉ Submodule.span F (v '' {j | j ∈ I ∧ j < i})
  have hD : D ⊆ I := filter_subset _ _
  have hli : LinearIndepOn F v (D : Set (Fin L)) := by
    apply independent_of_previous
    intro i hi hmem
    apply (mem_filter.mp hi).2
    refine Submodule.span_mono ?_ hmem
    exact Set.image_mono (fun _ h => ⟨hD h.1, h.2⟩)
  have heq : spanDim (v '' (D : Set (Fin L))) = D.card := by
    unfold spanDim
    rw [Set.image_eq_range]
    exact (finrank_span_eq_card hli).trans (Fintype.card_coe D)
  rw [← heq]
  exact Submodule.finrank_mono (Submodule.span_mono (Set.image_mono hD))

-- Keep 2s + 1 positions of a violation of rank s. This also treats rank zero.
private lemma thin_failure (v : Fin L → E) (h : ¬ Thin k q v) :
    ∃ s ∈ range L, ∃ I ∈ powersetCard s (univ : Finset (Fin L)),
      ∃ J ∈ powersetCard (s + 1) (univ : Finset (Fin L)), ∀ i ∈ J,
        let W := Submodule.span F (v '' {j | j ∈ I ∪ J ∧ j < i})
        k * Module.finrank F W ≤ 400 * q ∧ v i ∈ W := by
  simp only [Thin, not_forall, not_le] at h
  obtain ⟨T, hsmall, hmany⟩ := h
  let s := spanDim (v '' (T : Set (Fin L)))
  change 2 * s < T.card at hmany
  obtain ⟨U, hUT, hU⟩ := exists_subset_card_eq (show 2 * s + 1 ≤ T.card from hmany)
  let D := U.filter fun i => v i ∉ Submodule.span F (v '' {j | j ∈ U ∧ j < i})
  have hD : D ⊆ U := filter_subset _ _
  have few : D.card ≤ s :=
    (free_positions v U).trans (Submodule.finrank_mono
      (Submodule.span_mono (Set.image_mono hUT)))
  have enough : s + 1 ≤ (U \ D).card := by
    rw [card_sdiff_of_subset hD]
    omega
  obtain ⟨J, hJ, hsize⟩ := exists_subset_card_eq enough
  have hJU : J ⊆ U := hJ.trans sdiff_subset
  have bound : T.card ≤ L := by simpa using card_le_univ T
  refine ⟨s, mem_range.mpr (by omega), U \ J, mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
    J, mem_powersetCard.mpr ⟨subset_univ _, hsize⟩, ?_⟩
  · rw [card_sdiff_of_subset hJU]
    omega
  rw [sdiff_union_of_subset hJU]
  intro i hi
  constructor
  · refine (Nat.mul_le_mul_left k (Submodule.finrank_mono (Submodule.span_mono ?_))).trans
      hsmall
    exact Set.image_mono (fun _ h => hUT h.1)
  · by_contra hfree
    exact (mem_sdiff.mp (hJ hi)).2 (mem_filter.mpr ⟨hJU hi, hfree⟩)

end Dependence

section Restrictions
variable {α E : Type} [AddCommGroup E] [Module F E]
  (S : Finset α) (g : α → E)

private def priorSpan (U : Finset (Fin L)) {i : Fin L} (x : History α i) : Submodule F E :=
  Submodule.span F ((g ∘ x) '' {j | j.val ∈ U})

private lemma priorSpan_past (U : Finset (Fin L)) (X : Fin L → α) (i : Fin L) :
    priorSpan g U (past X i) =
      Submodule.span F ((fun j => g (X j)) '' {j | j ∈ U ∧ j < i}) := by
  unfold priorSpan
  congr 1
  ext y
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j.val, ⟨hj, mem_Iio.mp j.property⟩, rfl⟩
  · rintro ⟨j, ⟨hj, hlt⟩, rfl⟩
    exact ⟨⟨j, mem_Iio.mpr hlt⟩, hj, rfl⟩

-- At marked positions allow all points satisfying the dependence test.
private def restricted (A : Choices α L) (k q : ℕ) (I J : Finset (Fin L)) : Choices α L :=
  fun i x =>
    if i ∈ J then
      let W := priorSpan g (I ∪ J) x
      S.filter fun y => k * Module.finrank F W ≤ 400 * q ∧ g y ∈ W
    else A i x

variable [Fintype α]

-- Allowing all dependent choices at marked positions may add lists outside `paths A`.
private def markedPaths (A : Choices α L) (k q s : ℕ) : Finset (Fin L → α) :=
  (powersetCard s univ).biUnion fun I =>
    (powersetCard (s + 1) univ).biUnion fun J =>
      paths (restricted S g A k q I J)

variable [Module.Finite F E]

private lemma cover_failures (A : Choices α L) (hA : ∀ X ∈ paths A, ∀ i, X i ∈ S) :
    ((paths A).filter (fun X => ¬ Thin k q (fun i => g (X i)))).card ≤
      ∑ s ∈ range L, (markedPaths S g A k q s).card := by
  refine (card_le_card ?_).trans (card_biUnion_le (t := markedPaths S g A k q))
  intro X hX
  obtain ⟨hpath, hfail⟩ := mem_filter.mp hX
  obtain ⟨s, hs, I, hI, J, hJ, htest⟩ := thin_failure _ hfail
  refine mem_biUnion.mpr ⟨s, hs, mem_biUnion.mpr ⟨I, hI, mem_biUnion.mpr
    ⟨J, hJ, mem_paths.mpr ?_⟩⟩⟩
  intro i
  unfold restricted
  split
  · rename_i hi
    rw [priorSpan_past]
    exact mem_filter.mpr ⟨hA X hpath i, htest i hi⟩
  · exact mem_paths.mp hpath i

private lemma restricted_count (A : Choices α L) (hA : ∀ i x, (A i x).card = B)
    (hR : 1 ≤ R)
    (hg : ∀ T ⊆ S, R ≤ T.card → 400 * q < k * spanDim (g '' (T : Set α)))
    (I J : Finset (Fin L)) :
    (paths (restricted S g A k q I J)).card ≤ R ^ J.card * B ^ (L - J.card) := by
  calc
    _ ≤ ∏ i : Fin L, if i ∈ J then R else B := by
      apply paths_upper
      intro i x
      unfold restricted
      by_cases hi : i ∈ J
      · rw [ite_eq_left hi, ite_eq_left hi]
        let W := priorSpan g (I ∪ J) x
        let T := S.filter fun y => k * Module.finrank F W ≤ 400 * q ∧ g y ∈ W
        change T.card ≤ R
        by_contra! hT
        obtain ⟨y, hy⟩ := card_pos.mp (hR.trans hT.le)
        have hW : k * Module.finrank F W ≤ 400 * q := (mem_filter.mp hy).2.1
        have hle : spanDim (g '' (T : Set α)) ≤ Module.finrank F W := by
          apply Submodule.finrank_mono
          apply Submodule.span_le.mpr
          rintro _ ⟨z, hz, rfl⟩
          exact (mem_filter.mp hz).2.2
        exact (hg T (filter_subset _ _) hT.le).not_ge ((Nat.mul_le_mul_left k hle).trans hW)
      · rw [ite_eq_right hi, ite_eq_right hi, hA]
    _ = _ := by
      rw [prod_ite (fun _ => R) (fun _ => B), prod_const, prod_const]
      rw [filter_not, filter_mem_eq_inter, univ_inter, card_sdiff_of_subset (subset_univ _)]
      simp

private lemma marked_paths_count (A : Choices α L) (hA : ∀ i x, (A i x).card = B)
    (hL : 1 ≤ L) (hR : 1 ≤ R)
    (hg : ∀ T ⊆ S, R ≤ T.card → 400 * q < k * spanDim (g '' (T : Set α))) (s : ℕ) :
    (markedPaths S g A k q s).card ≤ (L ^ 2 * R) ^ (s + 1) * B ^ (L - (s + 1)) := by
  let n := R ^ (s + 1) * B ^ (L - (s + 1))
  let P (t : ℕ) := powersetCard t (univ : Finset (Fin L))
  have hP (t : ℕ) : (P t).card ≤ L ^ t := by
    simpa only [P, card_powersetCard, card_univ, Fintype.card_fin] using Nat.choose_le_pow L t
  have hp : (P s).card ≤ L ^ (s + 1) :=
    (hP s).trans (Nat.pow_le_pow_right hL (Nat.le_succ _))
  calc
    _ ≤ (P s).card * ((P (s + 1)).card * n) := by
      apply card_biUnion_le_card_mul
      intro I _
      apply card_biUnion_le_card_mul
      intro J hJ
      have hj := restricted_count S g A hA hR hg I J
      rw [(mem_powersetCard.mp hJ).2] at hj
      exact hj
    _ ≤ L ^ (s + 1) * (L ^ (s + 1) * n) :=
      Nat.mul_le_mul hp (Nat.mul_le_mul_right n (hP _))
    _ = _ := by rw [mul_pow, sq, mul_pow, mul_assoc, mul_assoc]

end Restrictions

private lemma geometric_bound (m : ℕ) (hm : 3 * m ≤ B) (n : ℕ) :
    2 * (∑ s ∈ range n, m ^ (s + 1) * B ^ (n - (s + 1))) ≤ B ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    let t := ∑ s ∈ range n, m ^ (s + 1) * B ^ (n - (s + 1))
    have ht : 2 * (t + B ^ n) ≤ 3 * B ^ n := by
      change 2 * t ≤ B ^ n at ih
      omega
    rw [sum_range_succ']
    have heq : (∑ s ∈ range n, m ^ (s + 1 + 1) * B ^ (n + 1 - (s + 1 + 1))) = m * t := by
      unfold t
      rw [mul_sum]
      apply sum_congr rfl
      intro s _
      rw [pow_succ' m (s + 1), mul_assoc, Nat.succ_sub_succ_eq_sub]
    rw [heq, pow_one, Nat.succ_sub_succ_eq_sub, Nat.sub_zero, ← mul_add, mul_left_comm,
      pow_succ' B]
    exact (Nat.mul_le_mul_left m ht).trans (by
      rw [← mul_assoc, mul_comm m]
      exact Nat.mul_le_mul_right _ hm)

/-- Under the two rank bounds, at least B^L / 2 ordered lists have independent
degree d evaluations and satisfy the product rank test, provided 3 L² R ≤ B. -/
theorem full_list_count (d : ℕ) (hd : 2 ≤ d) : FullListCount d := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hd
  intro a k q h L B R hL hR hcost S u hS heval hprod
  obtain ⟨A, hA, hpath⟩ := independent_choices (values (r + 2)) S hS heval
  let good (X : Fin L → V a) := Thin k q (fun i => products u (X i))
  have hbad : 2 * ((paths A).filter fun X => ¬ good X).card ≤ B ^ L := by
    have hcover := cover_failures (k := k) (q := q) S (products u) A
      (fun X hx => (hpath X hx).1)
    refine (Nat.mul_le_mul_left 2 hcover).trans ?_
    refine (Nat.mul_le_mul_left 2 (sum_le_sum (fun s _ =>
      marked_paths_count S (products u) A hA hL hR hprod s))).trans ?_
    rw [mul_assoc] at hcost
    exact geometric_bound _ hcost L
  have hgood : ((paths A).filter good).card ≤
      Nat.card {X : Fin L → V a // FullList (r + 2) k q S u X} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    apply card_le_card
    intro X hX
    obtain ⟨hx, ht⟩ := mem_filter.mp hX
    exact mem_filter.mpr ⟨mem_univ _, (hpath X hx).1, (hpath X hx).2, ht⟩
  have htotal := paths_lower A hA
  have hsplit := card_filter_add_card_filter_not (s := paths A) good
  omega

end PolynomialSums
