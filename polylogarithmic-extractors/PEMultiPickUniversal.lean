module

public import PEMultiPickReports

public section
noncomputable section

/-! # Exact tests from short exceptional lists shared by a pivot history -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {R X Y Z A : Type} [Fintype X] [Fintype Y] [Fintype Z]
  {k b : ℕ} {S : Finset R}

omit [Fintype X] [Fintype Y] in
theorem local_code (w : X → Z) (L : Z → R → Finset A) (a : X → R → A)
    (D : R → X → Prop) (hit : R → A → Y → ℂ) (S : Finset R)
    (hw : Fintype.card Z ≤ 2^k) (hl : ∀ z i, (L z i).card ≤ 2^b)
    (listed : ∀ i x, D i x → a x i ∈ L (w x) i) :
    ∃ (C : Type) (_ : Fintype C) (u : X → C) (v : C → Y → ℂ),
      Fintype.card C ≤ 2^(k+S.card*(b+1)) ∧
      ∀ x y, v (u x) y = ∏ i ∈ S, if D i x then hit i (a x i) y else 1 := by
  let C := Σ z : Z, (i : S) → Option ↥(L z i.val)
  let u (x : X) : C :=
    ⟨w x,fun i => if hi : D i.val x then some ⟨a x i.val,listed i.val x hi⟩ else none⟩
  let v (c : C) (y : Y) := ∏ i : S, (c.2 i).elim 1 (fun t => hit i.val t.val y)
  refine ⟨C,inferInstance,u,v,?_,?_⟩
  · unfold C
    rw [Fintype.card_sigma,pow_add,mul_comm S.card,pow_mul]
    have h (z : Z) : Fintype.card ((i : S) → Option ↥(L z i.val)) ≤
        (2^(b+1))^S.card := by
      rw [Fintype.card_pi]
      refine le_trans (prod_le_prod (fun i _ =>
        show Fintype.card (Option ↥(L z i.val)) ≤ 2^(b+1) from ?_)) ?_
      · rw [Fintype.card_option,Fintype.card_coe,pow_succ]
        have a := hl z i.val
        have c := Nat.one_le_pow b 2 (by decide)
        omega
      rw [prod_const,card_univ,Fintype.card_coe]
    refine le_trans (sum_le_sum (fun z _ => h z)) ?_
    rw [sum_const,card_univ,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hw
  intro x y
  unfold v
  rw [← prod_attach S]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : D i.val x <;> simp [u,h]

end PolylogExtractors.Mosaic.Joint

end

/-! ## Send the pivot panels once and the listed words by index -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

open Tower

variable {R I X Y Z : Type} [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l n b : ℕ} {P : FoldLayout j e f l}
  {p : X → ℝ} {word : R → I} {row : R → Cuts.State (deg j)}
  {F : X → I → Word n} {T : Finset R}

/-- The row fails and its assigned word appears on the reported list. -/
@[expose] def Report.listed (ρ : Report P word row F p T) (i : R) (x : X) :=
  trip P word row F p T i x ∧ F x (word i) ∈ ρ.names (disclose P word row F T x) i

/-- The row fails and its word lies outside the reported list. -/
@[expose] def Report.leftover (ρ : Report P word row F p T) :=
  unlisted P word row F p T ρ.names

/-- Bits for pivot panels and optional list indices at up to `N` rows. -/
@[expose] def indices (a e f l u N : ℕ) :=
  panelBits a e f l*u + N*(panelBits a e f l+1+1)

omit [Fintype Y] in
theorem Report.code (ρ : Report P word row F p T) (S : Finset R)
    (hit : R → Word n → Y → ℂ) :
    ∃ (C : Type) (_ : Fintype C) (u : X → C) (v : C → Y → ℂ),
      Fintype.card C ≤ 2^(indices (deg j) e f l T.card S.card) ∧
      ∀ x y, v (u x) y = ∏ i ∈ S, if ρ.listed i x then hit i (F x (word i)) y else 1 := by
  let : Fintype (Panel j e f l) := inferInstance
  refine local_code (k := panelBits (deg j) e f l*T.card)
    (disclose P word row F T) ρ.names (fun x i => F x (word i))
    ρ.listed hit S ?_ ρ.cost (fun i x hi => hi.2)
  unfold Panels
  rw [Fintype.card_fun,panel_size,Fintype.card_coe,panelBits,← pow_mul]

theorem message_left [Fintype Z] (u : X → Z) (v : Z → Y → ℂ) (h : Fintype.card Z ≤ 2^b) :
    Price b (fun x y => v (u x) y) := by
  let D (z : Z) (x : X) : ℂ := if z = u x then 1 else 0
  have eq : (fun x y => v (u x) y) = fun x y => ∑ z, D z x * v z y := by
    funext x y
    simp [D]
  rw [eq]
  simpa only [add_zero] using Price.sum univ (fun z x y => D z x * v z y)
    ((card_univ).trans_le h) (fun z _ => Price.sep (D z) (v z))

theorem message_right [Fintype Z] (u : Y → Z) (v : Z → X → ℂ) (h : Fintype.card Z ≤ 2^b) :
    Price b (fun x y => v (u y) x) := by
  let D (z : Z) (y : Y) : ℂ := if z = u y then 1 else 0
  have eq : (fun x y => v (u y) x) = fun x y => ∑ z, v z x * D z y := by
    funext x y
    simp [D]
  rw [eq]
  simpa only [add_zero] using Price.sum univ (fun z x y => v z x * D z y)
    ((card_univ).trans_le h) (fun z _ => Price.sep (v z) (D z))

end PolylogExtractors.Mosaic.Joint

end

/-! ## The listed factors on both sides have exact low rank -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K] [LinearOrder I] [Fintype I]
  [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l n s h m : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {word : R → I} {row : R → Cuts.State (deg j)}
  {F : X → I → Word n} {L : Y → I → Word n} {S : Finset R}

variable {T : Finset R} {valid : X → Y → Prop}

omit [LinearOrder I] [Fintype I] in
theorem paid_lists (M : Engine K (deg j) e f l) (s : ℕ)
    (ρ : Report P word row F p T) (τ : Report P word row L q T) (S : Finset R) :
    pricedOn valid (2*indices (deg j) e f l T.card S.card)
      (fun x y => ∏ i ∈ S,
        (if ρ.listed i x then clearOn P M s row i (F x (word i)) (L y (word i)) else 1) *
        (if τ.listed i y then clearOn P M s row i (F x (word i)) (L y (word i)) else 1)) := by
  obtain ⟨A,fa,u,v,hu,eq⟩ := ρ.code S
    (fun i a (y : Y) => clearOn P M s row i a (L y (word i)))
  obtain ⟨B,fb,w,z,hw,eq'⟩ := τ.code S
    (fun i b (x : X) => clearOn P M s row i (F x (word i)) b)
  rw [two_mul]
  refine (pricedOn.of_price ((message_left u v hu).mul (message_right w z hw))).agree ?_
  intro x y _
  rw [eq,eq',prod_mul_distrib]

/-- Cost of identifying exceptional rows, exchanging `k` records and testing the remaining group. -/
@[expose] def patchCost (a e f l m k N D : ℕ) :=
  N + (k * (quoteBits a e f l (batch m) + 1) + D)

omit [LinearOrder I] in
theorem Regime.paid_rest (r : Regime P M n s)
    (g : Margins n (deg j) s (Fintype.card I) h) (hp : Source p 0) (hq : Source q 0)
    (F : X → I → Word n) (L : Y → I → Word n)
    (word : R → I) (row : R → Cuts.State (deg j)) (size : batch m ≤ n^8)
    (A : R → X → Prop) (B : R → Y → Prop)
    (dis : ∀ x y, valid x y → Function.Injective (F x + L y))
    (ok : ∀ x y, valid x y → ¬ incorrect P M s m word row F L p q A B x y)
    {D : ℕ} (pool : ∀ U : Finset R, U.card < batch m → pricedOn valid D
      (fun x y => ∏ i ∈ U, clearOn P M s row i (F x (word i)) (L y (word i))))
    (k : ℕ) (S : Finset R) (hs : S.card < batch m + k*m) :
    pricedOn valid (2*patchCost (deg j) e f l m k S.card D)
      (fun x y => ∏ i ∈ S,
        (if A i x then clearOn P M s row i (F x (word i)) (L y (word i)) else 1) *
        (if B i y then clearOn P M s row i (F x (word i)) (L y (word i)) else 1)) := by
  have l := r.side_cost g (left := restricted p A) (right := fun _ => q)
    (fun _ => hold_source hp _) (fun _ => hq) F L word row size (fun i x _ => A i x)
    dis (fun x y h e => ok x y h (Or.inl e)) pool k S hs (fun U => free_left S U A)
  have t := r.side_cost g (left := fun _ => p) (right := restricted q B)
    (fun _ => hp) (fun _ => hold_source hq _) F L word row size (fun i _ y => B i y)
    dis (fun x y h e => ok x y h (Or.inr e)) pool k S hs (fun U => free_right S U B)
  rw [two_mul]
  exact (l.mul t).agree (fun _ _ _ => (prod_mul_distrib).symm)

end PolylogExtractors.Mosaic.Joint

end

/-! ## Repeated tests of a failed position give the same indicator -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K] [LinearOrder I] [Fintype I]
  [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l n s h m : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {word : R → I} {row : R → Cuts.State (deg j)}
  {F : X → I → Word n} {L : Y → I → Word n} {S : Finset R}

variable {T : Finset R} {valid : X → Y → Prop}

/-- Both sides pass the row's panel tests given the panels in `T`. -/
@[expose] def eligible (P : FoldLayout j e f l) (word : R → I) (row : R → Cuts.State (deg j))
    (F : X → I → Word n) (L : Y → I → Word n) (p : X → ℝ) (q : Y → ℝ)
    (x : X) (y : Y) (T : Finset R) (i : R) :=
  pass P word row F p x T i ∧ pass P word row L q y T i

private theorem pivotal_overlap (A B C D E : Prop) (z : ℂ) (one : z*z = z)
    (he : E ↔ ¬ (A ∨ B ∨ C ∨ D)) :
    ((if A then z else 1) * (if B then z else 1)) *
      ((if C then z else 1) * (if D then z else 1)) =
      if E then 1 else z := by
  simp only [he]
  by_cases a : A <;> by_cases b : B <;> by_cases c : C <;> by_cases d : D <;>
    simp [a,b,c,d,one]

omit [LinearOrder I] in
theorem Regime.paid (r : Regime P M n s)
    (g : Margins n (deg j) s (Fintype.card I) h) (hp : Source p 0) (hq : Source q 0)
    (ρ : Report P word row F p T) (τ : Report P word row L q T) (size : batch m ≤ n^8)
    (dis : ∀ x y, valid x y → Function.Injective (F x + L y))
    (ok : ∀ x y, valid x y → ¬ incorrect P M s m word row F L p q ρ.leftover τ.leftover x y)
    {D : ℕ} (pool : ∀ U : Finset R, U.card < batch m → pricedOn valid D
      (fun x y => ∏ i ∈ U, clearOn P M s row i (F x (word i)) (L y (word i))))
    (k : ℕ) (S : Finset R) (hs : S.card < batch m + k*m) :
    pricedOn valid (2*indices (deg j) e f l T.card S.card +
      2*patchCost (deg j) e f l m k S.card D)
      (fun x y => ∏ i ∈ S, if ready (eligible P word row F L p q x y) T i
        then 1 else clearOn P M s row i (F x (word i)) (L y (word i))) := by
  have rest := r.paid_rest g hp hq F L word row size ρ.leftover τ.leftover dis ok pool k S hs
  refine ((paid_lists M s ρ τ S).mul rest).agree ?_
  intro x y _
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  refine pivotal_overlap _ _ _ _ _ _ (by unfold clearOn; split <;> simp) ?_
  unfold Report.listed Report.leftover unlisted trip ready eligible
  tauto

end PolylogExtractors.Mosaic.Joint

end

/-! ## A fixed pivot list in the actual repeated grid -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K] [LinearOrder I] [Fintype I]
  [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l n s h m : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {word : R → I} {row : R → Cuts.State (deg j)}
  {F : X → I → Word n} {L : Y → I → Word n} {S : Finset R}

/-- Every row in `T` passes given earlier pivots and exceeds the hit cutoff. -/
@[expose] def excess (P : FoldLayout j e f l) (M : Engine K (deg j) e f l)
    (s : ℕ) (word : R → I) (row : R → Cuts.State (deg j))
    (F : X → I → Word n) (L : Y → I → Word n) (p : X → ℝ) (q : Y → ℝ)
    (T : Finset R) (x : X) (y : Y) :=
  ∀ i ∈ T, ready (eligible P word row F L p q x y) T i ∧
    cutoff (deg j) < measured P M s word row F L i x y

omit [LinearOrder I] [Fintype I] [Fintype R] in
theorem Regime.pivot_list [Fintype K] (r : Regime P M n s)
    (hp : Source p 0) (hq : Source q 0) (F : X → I → Word n) (L : Y → I → Word n)
    (word : R → I) (row : R → Cuts.State (deg j))
    (T : Finset R) (hu : T.card ≤ 2^deg j) :
    chance p q (excess P M s word row F L p q T) ≤
      (2*(1/2^(50*deg j)))^T.card * 2 := by
  obtain ⟨wide,size,room⟩ := pivot_area r.hk.width r.wide hu
  have law := fine_law (I := R) (J := Cuts.State (deg j))
    ((le_trans (by decide) r.hk.width).trans r.low) r.hk.width (r.hk.normalizer r.high)
    (Fintype.card_fin _) wide
  let tag (i : SiteIndex R (deg j)) := M.tag (atRow row i)
  have same (i j : SiteIndex R (deg j)) (e : tag i = tag j) : i.2 = j.2 :=
    congrArg (fun v : GridIndex _ => v.2) (M.tag.injective e)
  have d : Fintype.card (BundleIndex (deg j)) = bundleCount (deg j) := Fintype.card_fin _
  rw [← d] at size room law
  exact sparse_pivot law r.mask r.good.spreads M.enc r.good.onto r.good.size r.good.width
    size r.wide room same hp hq (unfoldRows P word row F) (unfoldRows P word row L)
    r.good.nonempty

end PolylogExtractors.Mosaic.Joint

end

/-! ## One failure event for every short product at a fixed pivot list -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K] [LinearOrder I] [Fintype I]
  [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l n s h m : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {word : R → I} {row : R → Cuts.State (deg j)}
  {F : X → I → Word n} {L : Y → I → Word n} {S : Finset R}

/-- Combined cost of list indices and corrections for both sides' ineligible rows. -/
@[expose] def priceRest (a e f l h N D : ℕ) :=
  2*indices a e f l (pivotCount a h) N +
  2*patchCost a e f l (smallKeep a h) (N / smallKeep a h + 1) N D

/-- For distinct sums outside `E`, small batch bounds give `priceRest` on ineligible rows in sets
of size at most `N`. -/
@[expose] def funded (P : FoldLayout j e f l) (M : Engine K (deg j) e f l)
    (s h N D : ℕ) (word : R → I) (row : R → Cuts.State (deg j))
    (F : X → I → Word n) (L : Y → I → Word n) (p : X → ℝ) (q : Y → ℝ)
    (T : Finset R) (E : X → Y → Prop) :=
  ∀ valid : X → Y → Prop, (∀ x y, valid x y → Function.Injective (F x + L y)) →
    (∀ x y, valid x y → ¬ E x y) →
    (∀ U : Finset R, U.card < batch (smallKeep (deg j) h) → pricedOn valid D
      (fun x y => ∏ i ∈ U, clearOn P M s row i (F x (word i)) (L y (word i)))) →
    ∀ S : Finset R, S.card ≤ N →
    pricedOn valid (priceRest (deg j) e f l h N D)
      (fun x y => ∏ i ∈ S, if ready (eligible P word row F L p q x y) T i
        then 1 else clearOn P M s row i (F x (word i)) (L y (word i)))

theorem Regime.common (r : Regime P M n s)
    (g : Margins n (deg j) s (Fintype.card I) h) (hp : Source p 0) (hq : Source q 0)
    (F : X → I → Word n) (L : Y → I → Word n)
    (sep : ∀ i k, word i = word k → row i = row k → i = k)
    (N D : ℕ) (T : Finset R) (small : T.card < pivotCount (deg j) h) :
    ∃ E : X → Y → Prop, chance p q E ≤ 2/(2:ℝ)^(40*h) ∧
      funded P M s h N D word row F L p q T E := by
  let v := smallKeep (deg j) h
  obtain ⟨ρ⟩ := r.report g hp F sep T small
  obtain ⟨τ⟩ := r.report g hq L sep T small
  refine ⟨_,r.incorrect_bound g hp hq F L sep rfl ρ.leftover τ.leftover ρ.sparse τ.sparse,?_⟩
  intro valid dis ok pool S hs
  have pos : 0 < v := by unfold v smallKeep pivotCount; positivity
  have fits : S.card < batch v + (N/v+1)*v := by
    have hu := Nat.mod_lt N pos
    have eu := Nat.mod_add_div N v
    rw [Nat.succ_mul,mul_comm (N/v)]
    omega
  refine (r.paid g hp hq ρ τ (g.little.trans g.big) dis ok pool _ S fits).mono ?_
  apply Nat.add_le_add
  · exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ small.le)
      (Nat.mul_le_mul_right _ hs))
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hs _)

end PolylogExtractors.Mosaic.Joint

end

/-! ## One exceptional set for all retained pivot lists and short products -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K] [LinearOrder I] [Fintype I]
  [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l n s h m : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {word : R → I} {row : R → Cuts.State (deg j)}
  {F : X → I → Word n} {L : Y → I → Word n} {S : Finset R}

theorem pivot_names {n a N h T s : ℕ} (g : Margins n a s T h) (size : N ≤ 2^(2*a)) :
    (N+1)^pivotCount a h ≤ 2^(12*h) := by
  have small : N+1 ≤ 2^(3*a) := by
    have pos := g.index.width
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 2*a+1 ≤ 3*a by omega))
    rw [pow_succ]
    have := Nat.one_le_pow (2*a) 2 (by decide)
    omega
  have u := (pivot_counts (show 1 ≤ a by have := g.index.width; omega) g.base).2
  refine (Nat.pow_le_pow_left small _).trans ?_
  rw [← pow_mul,mul_assoc]
  apply Nat.pow_le_pow_right (by decide)
  rw [add_mul] at u
  omega

theorem Regime.universal (r : Regime P M n s)
    (g : Margins n (deg j) s (Fintype.card I) h) (hp : Source p 0) (hq : Source q 0)
    (F : X → I → Word n) (L : Y → I → Word n)
    (sep : ∀ i k, word i = word k → row i = row k → i = k)
    (size : Fintype.card R ≤ 2^(2*deg j)) (N D : ℕ) :
    ∃ E : X → Y → Prop, chance p q E ≤ 1/(2:ℝ)^(2*h) ∧
      ∀ T : Finset R, T.card < pivotCount (deg j) h →
        funded P M s h N D word row F L p q T E := by
  let u := pivotCount (deg j) h
  let V := univ.filter fun T : Finset R => T.card < u
  choose! E cost eq using r.common g hp hq F L sep N D
  refine ⟨fun x y => ∃ T ∈ V, E T x y,?_,?_⟩
  · have card : (V.card : ℝ) ≤ 2^(12*h) := by
      have bound : V.card ≤ 2^(12*h) := le_trans
        (card_le_card (show V ⊆ univ.filter (fun T : Finset R => T.card ≤ u) from
          fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.le⟩))
        ((sparse_count u).trans (pivot_names g size))
      exact_mod_cast bound
    refine (chance_family (F := E) (S := V) hp hq
      (fun T ht => cost T (mem_filter.mp ht).2)).trans ?_
    refine (mul_le_mul_of_nonneg_right card (by positivity)).trans ?_
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
      ← pow_succ,← pow_add]
    exact pow_le_pow_right₀ one_le_two (by have := g.positive; omega)
  intro T ht valid dis ok
  exact eq T ht valid dis (fun x y h bad => ok x y h
    ⟨T,mem_filter.mpr ⟨mem_univ _,ht⟩,bad⟩)

end PolylogExtractors.Mosaic.Joint

end
