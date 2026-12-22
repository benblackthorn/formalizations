module

public import PEMultiPickPool
public import PEMultiPickUniversal

public section
noncomputable section

/-! # A common exceptional event for all unexpanded groups -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K] [LinearOrder I] [Fintype I]
  [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l n s h m : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {word : R → I} {row : R → Cuts.State (deg j)}
  {F : X → I → Word n} {L : Y → I → Word n} {S : Finset R}

/-- Logarithmic rank budget for testing a small batch at precision `2 * h`. -/
@[expose] def groupCost (C a e f l h : ℕ) := groupPrice C (panelBits a e f l)
  (siteBits e f l) (3*a) (2*h) (batch (smallKeep a h))

omit [LinearOrder I] [Fintype I] in
theorem PoolCost.rows {C : ℕ} (cost : PoolCost C)
    (P : FoldLayout j e f l) (M : Engine K (deg j) e f l) (s : ℕ)
    (word : R → I) (row : R → Cuts.State (deg j))
    (F : X → I → Word n) (L : Y → I → Word n)
    (size : Fintype.card R ≤ 2^(2*deg j)) (ha : 1 ≤ deg j) (hh : 1 ≤ h)
    (hp : Source p 0) (hq : Source q 0) :
    ∃ E : X → Y → Prop, chance p q E ≤ 1/(2:ℝ)^(2*h) ∧
      ∀ valid : X → Y → Prop, (∀ x y, valid x y → ¬ E x y) →
      ∀ U : Finset R, U.card < batch (smallKeep (deg j) h) →
      pricedOn valid (groupCost C (deg j) e f l h)
        (fun x y => ∏ i ∈ U, clearOn P M s row i (F x (word i)) (L y (word i))) := by
  have names : Fintype.card R + 1 ≤ 2^(3*deg j) :=
    (Nat.succ_le_succ size).trans (Nat.pow_lt_pow_right (by decide) (by omega))
  have grid : Fintype.card R * Fintype.card (Cuts.State (deg j)) ≤ 2^(3*deg j) := by
    rw [Fintype.card_fin]
    refine (Nat.mul_le_mul_right _ size).trans_eq ?_
    rw [← pow_add,show 2*deg j+deg j = 3*deg j by omega]
  let : Fintype (Panel j e f l) := inferInstance
  obtain ⟨E,err,fit⟩ := cost (t := batch (smallKeep (deg j) h))
    (H := 2*h) (measureRows P M s word row F L) (by omega : 1 ≤ 3*deg j)
    (by omega) names grid (panel_size j e f l).le (site_card e f l).le hp hq
  exact ⟨E,err,fun valid ok S hs => fit valid ok S hs.le⟩

theorem pivot_small {a h : ℕ} : pivotCount a h ≤ batch (smallKeep a h) := by
  refine le_trans ?_ (batch_reserve _)
  unfold smallKeep
  omega

end PolylogExtractors.Mosaic.Joint

end

/-! ## Dropping all numerical lists reaching the pivot limit -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K] [LinearOrder I] [Fintype I]
  [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l n s h m : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {word : R → I} {row : R → Cuts.State (deg j)}
  {F : X → I → Word n} {L : Y → I → Word n} {S : Finset R}

/-- Some `pivotCount` rows are successively eligible and all exceed the hit cutoff. -/
@[expose] def longList (P : FoldLayout j e f l) (M : Engine K (deg j) e f l)
    (s h : ℕ) (word : R → I) (row : R → Cuts.State (deg j))
    (F : X → I → Word n) (L : Y → I → Word n) (p : X → ℝ) (q : Y → ℝ) (x : X) (y : Y) :=
  ∃ T : Finset R, T.card = pivotCount (deg j) h ∧ excess P M s word row F L p q T x y

omit [LinearOrder I] in
theorem Regime.longList_bound [Fintype K] (r : Regime P M n s)
    (g : Margins n (deg j) s (Fintype.card I) h) (hp : Source p 0) (hq : Source q 0)
    (F : X → I → Word n) (L : Y → I → Word n) (word : R → I) (row : R → Cuts.State (deg j))
    (size : Fintype.card R ≤ 2^(2*deg j)) :
    chance p q (longList P M s h word row F L p q) ≤ 1/(2:ℝ)^(2*h) := by
  let u := pivotCount (deg j) h
  let N := Fintype.card R
  have bound : (N.choose u : ℝ) ≤ 2^(12*h) := by
    exact_mod_cast (Nat.choose_le_sub_pow N u).trans
      ((Nat.pow_le_pow_left (Nat.sub_le _ _) u).trans (pivot_names g size))
  refine le_trans (chance_exact (u := u) (F := excess P M s word row F L p q) hp hq ?_)
    ((mul_le_mul_of_nonneg_right bound (by positivity)).trans
      (pivot_spend (le_trans (by decide) r.hk.width) g.base))
  intro T ht
  have b := r.pivot_list hp hq F L word row T (ht.trans_le g.pivots)
  rw [ht] at b
  exact b

omit [LinearOrder I] [Fintype I] [Fintype R] in
theorem short_list {x : X} {y : Y} {T : Finset R}
    (ok : ¬ longList P M s h word row F L p q x y)
    (nz : ∀ i ∈ T, ready (eligible P word row F L p q x y) T i ∧
      (if measured P M s word row F L i x y = 0 then (1:ℝ) else 0) ≠
        cut (cutoff (deg j)) (measured P M s word row F L i x y)) :
    T.card < pivotCount (deg j) h := by
  by_contra! le
  apply ok
  exact pivot_prefix (eligible P word row F L p q x y)
    (fun i => cutoff (deg j) < measured P M s word row F L i x y) T le
    (fun i hi => ⟨(nz i hi).1,lt_of_not_ge fun ge =>
      (nz i hi).2 (cut_exact (cutoff_spec _).2.1 ge).symm⟩)

end PolylogExtractors.Mosaic.Joint

end

/-! ## Expand the pivot differences only after pooling the residual products -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {R X Y : Type} [DecidableEq R] [Fintype X] [Fintype Y] {L K q : ℕ}
  {valid : X → Y → Prop}

theorem hinges (S : Finset R) (M P : R → X → Y → ℂ) (hs : S.card ≤ q)
    (cut : ∀ i, Price L (P i))
    (pooled : ∀ U ⊆ S, pricedOn valid K (fun x y => ∏ i ∈ U, M i x y)) :
    pricedOn valid (q+(K+q*L)) (fun x y => ∏ i ∈ S, (M i x y - P i x y)) := by
  have neg (i : R) : Price L (fun x y => -(P i x y)) := by
    simpa only [mul_neg_one,add_zero] using (cut i).mul (Price.const (-1))
  let F (U : Finset R) (x : X) (y : Y) :=
    (∏ i ∈ U, M i x y) * (∏ i ∈ S \ U, -(P i x y))
  refine (pricedOn.sum S.powerset F ((card_powerset S).trans_le
    (Nat.pow_le_pow_right (by decide) hs)) ?_).agree ?_
  · intro U hu
    have hp := product_cost (S \ U) (fun i x y => -(P i x y)) neg
    exact (pooled U (mem_powerset.mp hu)).mul (pricedOn.of_price
      (hp.mono (Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans hs))))
  intro x y _
  simp only [sub_eq_add_neg,prod_add,F]

end PolylogExtractors.Mosaic.Joint

end

/-! ## Expand only the passing factors and keep every failed factor -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {R : Type} [LinearOrder R] {u : ℕ}

/-- Zero unless all pivots are eligible. Multiply `M - P` on `T`, `P` on eligible rows of `S \ T`
and `M` on ineligible rows of `S`. -/
@[expose] def trail (M P : R → ℝ) (e : Finset R → R → Prop) (S T : Finset R) :=
  (if ∀ i ∈ T, ready e T i then (1:ℝ) else 0) *
    (∏ i ∈ S \ T, if ready e T i then P i else 1) *
    (∏ i ∈ T, (M i - P i)) *
    ∏ i ∈ S, if ready e T i then 1 else M i

private theorem trail_eq (M P : R → ℝ) (e : Finset R → R → Prop)
    {S T : Finset R} (sub : T ⊆ S) :
    trail M P e S T =
      if Disjoint (exempt e S T) T then
        (∏ i ∈ S \ (T ∪ exempt e S T), P i) * (∏ i ∈ T, (M i - P i)) *
          (∏ i ∈ exempt e S T, M i) else 0 := by
  have eq : Disjoint (exempt e S T) T ↔ ∀ i ∈ T, ready e T i := by
    rw [disjoint_left]
    exact ⟨fun h i hi => Classical.byContradiction fun e' => h (mem_filter.mpr ⟨sub hi,e'⟩) hi,
      fun h i hi ht => (mem_filter.mp hi).2 (h i ht)⟩
  simp only [trail,eq]
  split
  · rw [one_mul]
    have h : S \ (T ∪ exempt e S T) = (S \ T).filter (ready e T) := by
      ext i
      simp only [exempt,mem_sdiff,mem_union,mem_filter]
      tauto
    rw [h,prod_filter,exempt,prod_filter]
    simp only [ite_not]
  simp

theorem trails (M P : R → ℝ) (e : Finset R → R → Prop) (S : Finset R)
    (hp : ∀ T ∈ S.powerset, (∀ i ∈ T, ready e T i ∧ M i ≠ P i) → T.card < u) :
    (∏ i ∈ S, M i) = ∑ T ∈ S.powerset.filter (fun T => T.card < u), trail M P e S T := by
  rw [tree M P e S u (S.card+1) hp (fun _ _ _ U hu _ =>
    Nat.lt_succ_of_le (card_le_card (mem_powerset.mp hu)))]
  refine sum_congr rfl fun T ht => ?_
  have sub : exempt e S T ⊆ S := filter_subset _ _
  rw [sum_eq_single_of_mem (exempt e S T) (mem_filter.mpr
    ⟨mem_powerset.mpr sub,Nat.lt_succ_of_le (card_le_card sub)⟩)]
  · rw [trail_eq M P e (mem_powerset.mp (mem_filter.mp ht).1)]
    simp only [true_and]
  exact fun U _ ne => ite_eq_right fun h => ne h.1

end PolylogExtractors.Mosaic.Joint

end

/-! ## Cost of one pivot list -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

/-- Logarithmic rank allowance for one pivot set, including ineligible rows. -/
@[expose] def trailCost (L K J q : ℕ) := q*(L+2)+(q+(K+q*L))+J

variable {R X Y : Type} [LinearOrder R] [Fintype X] [Fintype Y]
  {valid : X → Y → Prop} {L K J q : ℕ}

theorem trail_price (M P : R → X → Y → ℝ)
    (e : X → Y → Finset R → R → Prop)
    (S T : Finset R) (hs : S.card ≤ q) (sub : T ⊆ S)
    (cut : ∀ i, Price L (fun x y => (P i x y : ℂ)))
    (pool : ∀ U ⊆ T, pricedOn valid K (fun x y => ∏ i ∈ U, (M i x y : ℂ)))
    (all : Price 0 (fun x y => if ∀ i ∈ T, ready (e x y) T i then 1 else 0))
    (free : ∀ i, Price 0 (fun x y => if ready (e x y) T i then 1 else 0))
    (fails : pricedOn valid J (fun x y =>
      ∏ i ∈ S, if ready (e x y) T i then 1 else (M i x y : ℂ))) :
    pricedOn valid (trailCost L K J q) (fun x y =>
      (trail (fun i => M i x y) (fun i => P i x y) (e x y) S T : ℂ)) := by
  let B (i : R) (x : X) (y : Y) := if ready (e x y) T i then (P i x y : ℂ) else 1
  have hb : Price (q*(L+2)) (fun x y => ∏ i ∈ S \ T, B i x y) :=
    (product_cost _ B (fun i => mask_cost _ (free i) (cut i))).mono
      (Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans hs))
  have first := all.mul hb
  rw [zero_add] at first
  have hd := hinges T (fun i x y => (M i x y : ℂ)) (fun i x y => (P i x y : ℂ))
    ((card_le_card sub).trans hs) cut pool
  refine (((pricedOn.of_price first).mul hd).mul fails).agree ?_
  intro x y _
  simp only [trail,B,Complex.ofReal_mul,Complex.ofReal_prod,Complex.ofReal_sub,
    apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero]

end PolylogExtractors.Mosaic.Joint

end

/-! ## A common approximation event controls every short monomial -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {R X Y : Type} [LinearOrder R] [Fintype X] [Fintype Y]
  {valid : X → Y → Prop} {L K J q u : ℕ}

theorem monomial_price (M P : R → X → Y → ℝ)
    (e : X → Y → Finset R → R → Prop)
    (S : Finset R) (hs : S.card ≤ q)
    (cut : ∀ i, Price L (fun x y => (P i x y : ℂ)))
    (pool : ∀ U : Finset R, U.card < u →
      pricedOn valid K (fun x y => ∏ i ∈ U, (M i x y : ℂ)))
    (all : ∀ T, Price 0 (fun x y => if ∀ i ∈ T, ready (e x y) T i then 1 else 0))
    (free : ∀ T i, Price 0 (fun x y => if ready (e x y) T i then 1 else 0))
    (fails : ∀ T : Finset R, T.card < u → pricedOn valid J (fun x y =>
      ∏ i ∈ S, if ready (e x y) T i then 1 else (M i x y : ℂ)))
    (few : ∀ x y, valid x y → ∀ T : Finset R,
      (∀ i ∈ T, ready (e x y) T i ∧ M i x y ≠ P i x y) → T.card < u) :
    pricedOn valid (q+trailCost L K J q)
      (fun x y => ∏ i ∈ S, (M i x y : ℂ)) := by
  let Tm (T : Finset R) (x : X) (y : Y) :=
    (trail (fun i => M i x y) (fun i => P i x y) (e x y) S T : ℂ)
  have size : (S.powerset.filter fun T => T.card < u).card ≤ 2^q :=
    (card_filter_le _ _).trans ((card_powerset S).trans_le
      (Nat.pow_le_pow_right (by decide) hs))
  refine (pricedOn.sum _ Tm size ?_).agree ?_
  · intro T ht
    obtain ⟨sub,small⟩ := mem_filter.mp ht
    exact trail_price M P e S T hs (mem_powerset.mp sub) cut
      (fun V hV => pool V ((card_le_card hV).trans_lt small)) (all T) (free T) (fails T small)
  intro x y h
  have eq := trails (fun i => M i x y) (fun i => P i x y) (e x y) S
    (fun T _ => few x y h T)
  rw [← Complex.ofReal_prod,eq,Complex.ofReal_sum]

end PolylogExtractors.Mosaic.Joint

end

/-! ## Passing a fixed pivot test is a rectangle -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K] [LinearOrder I] [Fintype I]
  [LinearOrder R] [Fintype X] [Fintype Y]
  {j e f l n s h m : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {word : R → I} {row : R → Cuts.State (deg j)}
  {F : X → I → Word n} {L : Y → I → Word n} {S : Finset R}

variable {T : Finset R}

omit [LinearOrder I] [Fintype I] in
theorem ready_price (P : FoldLayout j e f l) (word : R → I) (row : R → Cuts.State (deg j))
    (F : X → I → Word n) (L : Y → I → Word n) (p : X → ℝ) (q : Y → ℝ)
    (T : Finset R) (i : R) :
    Price 0 (fun x y => if ready (eligible P word row F L p q x y) T i then 1 else 0) := by
  let u (x : X) := ready (pass P word row F p x) T i
  let v (y : Y) := ready (pass P word row L q y) T i
  have eq (x : X) (y : Y) : (if ready (eligible P word row F L p q x y) T i then (1:ℂ) else 0) =
      (if u x then 1 else 0) * (if v y then 1 else 0) := by
    have iff : ready (eligible P word row F L p q x y) T i ↔ u x ∧ v y := Iff.rfl
    by_cases a : u x <;> by_cases b : v y <;> simp [iff,a,b]
  simp_rw [eq]
  exact Price.sep _ _

omit [LinearOrder I] [Fintype I] in
theorem all_price (P : FoldLayout j e f l) (word : R → I) (row : R → Cuts.State (deg j))
    (F : X → I → Word n) (L : Y → I → Word n) (p : X → ℝ) (q : Y → ℝ)
    (T : Finset R) :
    Price 0 (fun x y => if ∀ i ∈ T, ready (eligible P word row F L p q x y) T i then 1 else 0) := by
  let f (i : R) (x : X) (y : Y) : ℂ :=
    if ready (eligible P word row F L p q x y) T i then 1 else 0
  have h := product_cost T f (ready_price P word row F L p q T)
  simpa only [mul_zero,f,prod_boole] using h

end PolylogExtractors.Mosaic.Joint

end

/-! ## Rank bound for approximating a short product of empty-row indicators -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K] [LinearOrder I] [Fintype I]
  [LinearOrder R] [Fintype X] [Fintype Y]
  {j e f l n s h m : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {word : R → I} {row : R → Cuts.State (deg j)}
  {F : X → I → Word n} {L : Y → I → Word n} {S : Finset R}

/-- Cost of summing pivot terms for one product of at most `N` rows. -/
@[expose] def singleCost (a e f l h N D : ℕ) := N +
  trailCost (cutPrice a e f l) D (priceRest a e f l h N D) N

/-- Real indicator of zero hits on the designated row and word pair. -/
@[expose] def markedEmpty (P : FoldLayout j e f l) (M : Engine K (deg j) e f l)
    (s : ℕ) (word : R → I) (row : R → Cuts.State (deg j))
    (F : X → I → Word n) (L : Y → I → Word n) (i : R) (x : X) (y : Y) : ℝ :=
  if measured P M s word row F L i x y = 0 then 1 else 0

omit [LinearOrder I] [Fintype I] in
theorem one_monomial {D N : ℕ} {valid : X → Y → Prop} (hs : S.card ≤ N)
    (dis : ∀ x y, valid x y → Function.Injective (F x + L y))
    (short : ∀ x y, valid x y → ¬ longList P M s h word row F L p q x y)
    {E : X → Y → Prop} (ok : ∀ x y, valid x y → ¬ E x y)
    (fund : ∀ T : Finset R, T.card < pivotCount (deg j) h →
        funded P M s h N D word row F L p q T E)
    (pool : ∀ U : Finset R, U.card < batch (smallKeep (deg j) h) → pricedOn valid D
      (fun x y => ∏ i ∈ U, clearOn P M s row i (F x (word i)) (L y (word i)))) :
    pricedOn valid (singleCost (deg j) e f l h N D)
      (fun x y => ∏ i ∈ S, clearOn P M s row i (F x (word i)) (L y (word i))) := by
  let V := markedEmpty P M s word row F L
  have eq (i : R) (x : X) (y : Y) :
      (V i x y : ℂ) = clearOn P M s row i (F x (word i)) (L y (word i)) := by
    unfold V markedEmpty measured clearOn
    split <;> simp
  have ps (U : Finset R) (hu : U.card < pivotCount (deg j) h) :
      pricedOn valid D (fun x y => ∏ i ∈ U, (V i x y : ℂ)) := by
    simp_rw [eq]
    exact pool U (hu.trans_le pivot_small)
  simp_rw [← eq]
  refine monomial_price V (fun i x y => cut (cutoff (deg j)) (measured P M s word row F L i x y))
    (eligible P word row F L p q) S hs (measured_cut P M s word row F L) ps
    (all_price P word row F L p q) (ready_price P word row F L p q) ?_ ?_
  · intro T ht
    simp_rw [eq]
    exact fund T ht valid dis ok pool S hs
  exact fun x y hx T nz => short_list (short x y hx) nz

end PolylogExtractors.Mosaic.Joint

end
