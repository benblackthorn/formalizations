module

public import PEMultiPickDeletion

public section
noncomputable section

/-! # A finite common set of schedules for the two sides -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {I : Type} [DecidableEq I]

abbrev Schedule (S : Finset I) := S → Fin (S.card+1)

@[expose] def time (S : Finset I) (t : Schedule S) (i : I) :=
  if h : i ∈ S then (t ⟨i,h⟩).val else 0

@[expose] def checkAt (S : Finset I) (t : Schedule S) (i : I) :=
  active S (time S t) i

@[expose] def survivors (S : Finset I) (t : Schedule S) := S.filter fun i => time S t i = 0

theorem schedule_card (S : Finset I) : Fintype.card (Schedule S) = (S.card+1)^S.card := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]

theorem checkAt_mem {S : Finset I} (t : Schedule S) {i : I} (hi : i ∈ S) :
    i ∈ checkAt S t i := mem_filter.mpr ⟨hi,le_rfl⟩

theorem checkAt_sub (S : Finset I) (t : Schedule S) (i : I) :
    checkAt S t i ⊆ S := filter_subset _ _

theorem schedule (bad : Finset I → I → Prop) (S : Finset I) :
    ∃ t : Schedule S,
      (∀ i ∈ S, i ∉ survivors S t → bad (checkAt S t i) i) ∧
      (∀ i ∈ survivors S t, ¬ bad (survivors S t) i) := by
  obtain ⟨d,hd,del,keep⟩ := deletion bad S
  let t : Schedule S := fun i => ⟨d i.val,Nat.lt_succ_of_le (hd i.val)⟩
  have eq (i : I) (hi : i ∈ S) : time S t i = d i := by simp only [time,hi,↓reduceDIte,t]
  have same : survivors S t = S.filter fun i => d i = 0 := by
    exact filter_congr fun i hi => by rw [eq _ hi]
  refine ⟨t,?_,by rwa [same]⟩
  intro i hi hn
  have h : checkAt S t i = active S d i :=
    filter_congr fun j hj => by rw [eq _ hj,eq _ hi]
  rw [h]
  exact del i hi (Nat.pos_of_ne_zero fun e => hn (mem_filter.mpr ⟨hi,(eq i hi).trans e⟩))

end PolylogExtractors.Mosaic.Joint

end

/-! ## Counting failed checks away from the two lists of poor labels -/

section

open Classical Finset Function

namespace PolylogExtractors.Mosaic.Joint

variable {I A : Type} [LinearOrder I] [Fintype I] [Fintype A] {p : A → ℝ}
  {δ : ℝ} {m : ℕ}

@[expose] def tooMany (S : Finset I) (m : ℕ) (E : Finset I → I → (I → A) → Prop)
    (ω : I → A) :=
  ∃ t : Schedule S, m ≤ (S.filter fun i => E (checkAt S t i) i ω).card

theorem marked_bound (hp : Source p 0) (hδ : 0 ≤ δ) (m : ℕ)
    (E : Finset I → I → (I → A) → Prop)
    (past : ∀ C, ∀ i ∈ C, ∀ j, i < j → ∀ ω a, (E C i (update ω j a) ↔ E C i ω))
    (bound : ∀ C, ∀ i ∈ C, ∀ ω, prob p (fun a => E C i (update ω i a)) ≤ δ)
    (S : Finset I) :
    prob (tensor p) (tooMany S m E) ≤
      (((S.card+1 : ℕ)^S.card : ℕ) : ℝ) * (2^S.card * δ^m) := by
  have law := tensor_source I hp
  let test (t : Schedule S) (i : I) (ω : I → A) := i ∈ S ∧ E (checkAt S t i) i ω
  have step (t : Schedule S) (U : Finset I) :
      prob (tensor p) (fun ω => ∀ i ∈ U, test t i ω) ≤ δ^U.card := by
    refine ordered_product hp hδ _ ?_ ?_ U
    · intro i j h ω a
      exact and_congr_right fun hi => past _ _ (checkAt_mem t hi) j h ω a
    intro i ω
    by_cases hi : i ∈ S
    · simp only [test,hi,true_and]
      exact bound _ _ (checkAt_mem t hi) ω
    simpa only [prob,test,hi,false_and,↓reduceIte,mul_zero,sum_const_zero] using hδ
  let event (t : Schedule S) (ω : I → A) :=
    ∃ U ∈ S.powersetCard m, ∀ i ∈ U, test t i ω
  have cost (t : Schedule S) : prob (tensor p) (event t) ≤ 2^S.card * δ^m := by
    have hc : (S.powersetCard m).card ≤ 2^S.card :=
      (card_le_card (show S.powersetCard m ⊆ S.powerset from fun U hU =>
        mem_powerset.mpr (mem_powersetCard.mp hU).1)).trans_eq (card_powerset S)
    refine (prob_family law _ (fun U ω => ∀ i ∈ U, test t i ω) (b := δ^m) ?_).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity))
    exact fun U hU => (step t U).trans_eq (by rw [(mem_powersetCard.mp hU).2])
  have use := prob_family law univ event (fun t _ => cost t)
  rw [card_univ,schedule_card] at use
  refine (prob_mono law ?_).trans use
  rintro ω ⟨t,ht⟩
  obtain ⟨U,hu,he⟩ := exists_subset_card_eq ht
  refine ⟨t,mem_univ _,U,mem_powersetCard.mpr ⟨hu.trans (filter_subset ..),he⟩,?_⟩
  exact fun i hi => mem_filter.mp (hu hi)

end PolylogExtractors.Mosaic.Joint

end

/-! ## Deterministic deletion on a sample with few marked failures -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {I A : Type} [LinearOrder I]

/-- Positions failing a row test with both labels outside their lists. -/
@[expose] def missed (bad poorLeft poorRight : Finset I → I → (I → A) → Prop)
    (C : Finset I) (i : I) (ω : I → A) :=
  bad C i ω ∧ ¬ poorLeft C i ω ∧ ¬ poorRight C i ω

@[expose] def largeParts (S : Finset I) (m : ℕ) :=
  S.powerset.filter fun U => S.card ≤ U.card + 3*m

theorem remove (S : Finset I) (m : ℕ) (bad poorLeft poorRight : Finset I → I → (I → A) → Prop)
    (ω : I → A) (left : ¬ tooMany S m poorLeft ω) (right : ¬ tooMany S m poorRight ω)
    (fails : ¬ tooMany S m (missed bad poorLeft poorRight) ω) :
    ∃ U ∈ largeParts S m, ∀ i ∈ U, ¬ bad U i ω := by
  obtain ⟨t,del,keep⟩ := schedule (fun C i => bad C i ω) S
  let D (E : Finset I → I → (I → A) → Prop) := S.filter fun i => E (checkAt S t i) i ω
  have hl : (D poorLeft).card < m := lt_of_not_ge fun h => left ⟨t,h⟩
  have hr : (D poorRight).card < m := lt_of_not_ge fun h => right ⟨t,h⟩
  let M := missed bad poorLeft poorRight
  have hm : (D M).card < m := lt_of_not_ge fun h => fails ⟨t,h⟩
  let U := survivors S t
  have cover : S ⊆ U ∪ (D poorLeft ∪ (D poorRight ∪ D M)) := by
    intro i hi
    by_cases h : i ∈ U
    · exact mem_union_left _ h
    refine mem_union_right _ ?_
    by_cases h₁ : poorLeft (checkAt S t i) i ω
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,h₁⟩)
    refine mem_union_right _ ?_
    by_cases h₂ : poorRight (checkAt S t i) i ω
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,h₂⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hi,del i hi h,h₁,h₂⟩)
  have h₁ := (card_le_card cover).trans (card_union_le _ _)
  have h₂ := card_union_le (D poorLeft) (D poorRight ∪ D M)
  have h₃ := card_union_le (D poorRight) (D M)
  exact ⟨U,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),by omega⟩,keep⟩

end PolylogExtractors.Mosaic.Joint

end

/-! ## A batch can be rescued by its large passing sublists -/

section

open Classical Finset Function

namespace PolylogExtractors.Mosaic.Joint

variable {I A X : Type} [LinearOrder I] [Fintype I] [Fintype A] [Fintype X]
  {p : A → ℝ} {δ : ℝ} {m : ℕ}

omit [LinearOrder I] [Fintype I] in
/-- The rescue sum charges only the retained set, even though several
different deletion sequences might have produced it. -/
theorem charge_sets (S : Finset I) (U : Finset (Finset I)) (sub : U ⊆ S.powerset)
    (q : X → ℝ) (hq : Source q 0) (G : Finset I → X → Prop) (W : Finset I → ℝ)
    (cost : ∀ J ∈ U, prob q (G J) ≤ W J)
    (cover : 1/2 ≤ prob q (fun x => ∃ J ∈ U, G J x)) :
    1/4 ≤ (2:ℝ)^S.card * ∑ J ∈ U, W J ^ 2 := by
  have large : 1/2 ≤ ∑ J ∈ U, W J := by
    refine cover.trans (le_trans ?_ (sum_le_sum cost))
    unfold prob
    rw [sum_comm (s := U)]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hq.1 x)
    have hn (J : Finset I) (_ : J ∈ U) : (0:ℝ) ≤ if G J x then 1 else 0 :=
      ite_nonneg zero_le_one le_rfl
    split
    · next h =>
        obtain ⟨J,hJ,hx⟩ := h
        exact le_trans (ite_eq_left hx).symm.le (single_le_sum hn hJ)
    exact sum_nonneg hn
  have cs : (∑ J ∈ U, W J)^2 ≤ U.card * ∑ J ∈ U, W J ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq U (fun _ => (1:ℝ)) W
  have card : U.card ≤ 2^S.card := (card_le_card sub).trans_eq (card_powerset S)
  rw [show (1:ℝ)/4 = (1/2)^2 by norm_num]
  exact (pow_le_pow_left₀ (by norm_num) large 2).trans (cs.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast card) (sum_nonneg fun _ _ => sq_nonneg _)))

theorem keep (hp : Source p 0) (hδ : 0 ≤ δ) (S : Finset I) (m : ℕ)
    (small : (((S.card+1 : ℕ)^S.card : ℕ) : ℝ) * (2^S.card * δ^m) ≤ 1/4)
    (bad poorLeft poorRight : Finset I → I → (I → A) → Prop)
    (nice : (I → A) → Prop)
    (likely : prob (tensor p) (fun ω => ¬ nice ω) ≤ 1/4)
    (left : ∀ ω, nice ω → ¬ tooMany S m poorLeft ω)
    (right : ∀ ω, nice ω → ¬ tooMany S m poorRight ω)
    (past : ∀ C, ∀ i ∈ C, ∀ j, i < j → ∀ ω a,
       (missed bad poorLeft poorRight C i (update ω j a) ↔ missed bad poorLeft poorRight C i ω))
    (bound : ∀ C, ∀ i ∈ C, ∀ ω, prob p (fun a =>
       missed bad poorLeft poorRight C i (update ω i a)) ≤ δ)
    (W : Finset I → ℝ) (charge : ∀ U ∈ largeParts S m,
      prob (tensor p) (fun ω => nice ω ∧ ∀ i ∈ U, ¬ bad U i ω) ≤ W U) :
    1/4 ≤ (2:ℝ)^S.card * ∑ U ∈ largeParts S m, W U ^ 2 := by
  have law := tensor_source I hp
  let lost := tooMany S m (missed bad poorLeft poorRight)
  have few : prob (tensor p) lost ≤ 1/4 :=
    (marked_bound hp hδ m _ past bound S).trans small
  let ok (U : Finset I) (ω : I → A) := nice ω ∧ ∀ i ∈ U, ¬ bad U i ω
  let done (ω : I → A) := ∃ U ∈ largeParts S m, ok U ω
  refine charge_sets S _ (filter_subset _ _) _ law ok W charge ?_
  have fail : prob (tensor p) (fun ω => ¬ done ω) ≤ 1/4+1/4 := by
    refine le_trans (prob_mono law ?_)
      ((prob_union law (fun ω => ¬ nice ω) lost).trans (add_le_add likely few))
    intro ω h
    by_contra! good
    obtain ⟨U,hU,pas⟩ := remove S m bad poorLeft poorRight ω
      (left _ good.1) (right _ good.1) good.2
    exact h ⟨U,hU,good.1,pas⟩
  change 1/2 ≤ prob (tensor p) done
  linarith only [fail,prob_compl law done]

end PolylogExtractors.Mosaic.Joint

end

/-! ## Two families of prefix tests with a common deletion schedule -/

section

open Classical Finset Function

namespace PolylogExtractors.Mosaic.Joint
open Amplify

variable {I J : Type} [LinearOrder I] [Fintype I] [LinearOrder J] [Fintype J]
  {μ δ : ℝ} {B t m : ℕ}

abbrev Scan (I J : Type) := Finset I → I → (I → Finset J) → Finset J → J → Prop

@[expose] def readsPast (P : Scan I J) :=
  ∀ C i k, i ≤ k → ∀ ω U, P C i (update ω k U) = P C i ω

@[expose] def sparse (P : Scan I J) (B : ℕ) (C : Finset I) (i : I) (ω : I → Finset J) :=
  poor B (P C i ω) (ω i)

@[expose] def dropRow (P Q : Scan I J) (t : ℕ) (C : Finset I) (i : I)
    (ω : I → Finset J) :=
  (ω i).card ≤ t ∧ (failed (P C i ω) (ω i) ∨ failed (Q C i ω) (ω i))

@[expose] def regularDrop (P Q : Scan I J) (B t : ℕ) :=
  missed (dropRow P Q t) (sparse P B) (sparse Q B)

variable {P Q : Scan I J}

omit [Fintype I] in
theorem regular_past (hp : readsPast P) (hq : readsPast Q) (C : Finset I)
    {i j : I} (lt : i < j) (ω : I → Finset J) (U : Finset J) :
    regularDrop P Q B t C i (update ω j U) ↔ regularDrop P Q B t C i ω := by
  simp only [regularDrop,missed,dropRow,sparse,hp _ _ _ lt.le,hq _ _ _ lt.le,
    update_of_ne lt.ne]

omit [Fintype I] in
theorem regular_bound (hμ : 0 ≤ μ) (hm : μ ≤ 1) (hp : readsPast P) (hq : readsPast Q)
    (C : Finset I) (i : I) (ω : I → Finset J) :
    prob (pathWeight μ) (fun U => regularDrop P Q B t C i (update ω i U)) ≤ 2*(t:ℝ)*B*μ := by
  simp only [regularDrop,missed,dropRow,sparse,hp _ _ _ le_rfl,hq _ _ _ le_rfl,update_self]
  exact missed_bound hμ hm B t _ _

theorem scan_keep (hμ : 0 ≤ μ) (hm : μ ≤ 1) (hp : readsPast P) (hq : readsPast Q)
    (S : Finset I) (m : ℕ) (hδ : 0 ≤ δ) (le : 2*(t:ℝ)*B*μ ≤ δ)
    (small : (((S.card+1 : ℕ)^S.card : ℕ) : ℝ) * (2^S.card * δ^m) ≤ 1/4)
    (nice : (I → Finset J) → Prop)
    (likely : prob (tensor (pathWeight μ)) (fun ω => ¬ nice ω) ≤ 1/4)
    (left : ∀ ω, nice ω → ¬ tooMany S m (sparse P B) ω)
    (right : ∀ ω, nice ω → ¬ tooMany S m (sparse Q B) ω)
    (W : Finset I → ℝ) (charge : ∀ U ∈ largeParts S m,
      prob (tensor (pathWeight μ)) (fun ω => nice ω ∧ ∀ i ∈ U, ¬ dropRow P Q t U i ω) ≤ W U) :
    1/4 ≤ (2:ℝ)^S.card * ∑ U ∈ largeParts S m, W U ^ 2 :=
  keep (coin_source J hμ hm) hδ S m small _ _ _ nice likely left right
    (fun C _ _ _ lt => regular_past hp hq C lt)
    (fun C i _ ω => (regular_bound hμ hm hp hq C i ω).trans le) W charge

end PolylogExtractors.Mosaic.Joint

end

/-! ## A prefix within a sampled row -/

section

open Classical Finset Function

namespace PolylogExtractors.Mosaic.Joint
open Amplify

variable {I J : Type} [LinearOrder I] [LinearOrder J] [Fintype J]

@[expose] def frame (C : Finset I) (i : I) (ω : I → Finset J) (T : Finset J) :=
  join (fun r : C => if r.val < i then ω r.val else if r.val = i then T else ∅)

theorem frame_past (C : Finset I) {i k : I} (le : i ≤ k) (ω : I → Finset J)
    (U T : Finset J) : frame C i (update ω k U) T = frame C i ω T := by
  unfold frame
  refine congrArg join (funext fun r => ?_)
  by_cases h : r.val < i
  · rw [update_of_ne (h.trans_le le).ne]
  simp only [h,↓reduceIte]

theorem frame_before (C : Finset I) (i : C) (ω : I → Finset J) (j : J) :
    frame C i.val ω (before (ω i.val) j) =
      before (join (fun k : C => ω k.val)) (toLex (i,j)) := by
  ext v
  obtain ⟨⟨k,t⟩,rfl⟩ := toLex.surjective v
  simp only [frame,join,before,mem_filter,mem_univ,true_and,ofLex_toLex,Prod.Lex.toLex_lt_toLex]
  rcases lt_trichotomy k i with h|h|h
  · simp [h]
  · subst k
    simp
  simp [not_lt.mpr h.le,h.ne']

/-- Every revealed cell belongs to an earlier row or to the current prefix. -/
theorem frame_mem {C : Finset I} {i : I} {ω : I → Finset J}
    {T : Finset J} (sub : T ⊆ ω i)
    {v : Lex (C × J)} (hv : v ∈ frame C i ω T) :
    (ofLex v).2 ∈ ω (ofLex v).1.val := by
  have ht := (mem_filter.mp hv).2
  dsimp only at ht
  split at ht
  · exact ht
  split at ht
  · next eq => rw [eq]; exact sub ht
  exact False.elim (notMem_empty _ ht)

end PolylogExtractors.Mosaic.Joint

end

/-! ## Reading the tests in row order -/

section

open Classical Finset Function

namespace PolylogExtractors.Mosaic.Joint
open Amplify

variable {I J X : Type} [LinearOrder I] [LinearOrder J] [Fintype J]

abbrev Run (I J X : Type) := (C : Finset I) → X → Finset (Lex (C × J)) → Lex (C × J) → Prop

@[expose] def scan (t : Run I J X) (x : X) : Scan I J :=
  fun C i ω T j => if hi : i ∈ C then t C x (frame C i ω T) (toLex (⟨i,hi⟩,j)) else True

theorem scan_past (t : Run I J X) (x : X) : readsPast (scan t x) := by
  intro C i k hik ω U
  funext T j
  simp only [scan,frame_past _ hik]

theorem scan_trace {t : Run I J X} {x : X} {C : Finset I} {ω : I → Finset J}
    (pass : ∀ i ∈ C, ¬ failed (scan t x C i ω) (ω i)) :
    traceOK (t C) x (join (fun i : C => ω i.val)) := by
  intro v hv
  obtain ⟨⟨i,j⟩,rfl⟩ := toLex.surjective v
  rw [← frame_before C i ω j]
  have h : scan t x C i.val ω (before (ω i.val) j) j :=
    Classical.byContradiction (fun e => pass _ i.property ⟨j,(mem_filter.mp hv).2,e⟩)
  simpa only [scan,dite_eq_left i.property] using h

omit [LinearOrder I] in
theorem nice_inj {S C : Finset I} {ω : I → Finset J} {a : ℕ} (sub : C ⊆ S)
    (ok : nice S a ω) {A : Type} (tag : Lex (C × J) → A)
    (sep : ∀ u v, tag u = tag v → (ofLex u).2 = (ofLex v).2) :
    Set.InjOn tag ↑(join (fun i : C => ω i.val)) := by
  intro u hu v hv eq
  have eu := (mem_filter.mp hu).2
  have ev := (mem_filter.mp hv).2
  have ej := sep u v eq
  rw [← ej] at ev
  exact ofLex.injective (Prod.ext (Subtype.ext
    (ok.2 _ (sub (ofLex u).1.property) _ (sub (ofLex v).1.property) _ eu ev)) ej)

end PolylogExtractors.Mosaic.Joint

end
