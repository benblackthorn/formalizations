module

public import PEMultiPickAverage

public section
noncomputable section

/-! # Averaging the repeated row estimate -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower
local notation "𝔽" => ZMod 2

variable {R I X Y : Type} [LinearOrder R] [Fintype R] [LinearOrder I] [Fintype I]
  [Fintype X] [Fintype Y] {j e f l d n : ℕ} {p : X → ℝ} {q : Y → ℝ}
  {mul : Word f → Word f → Word f} {c : Word (e/2) → Word e → Word f}
  {π : Word f →ₗ[𝔽] Word d} {μ : ℝ} {P : FoldLayout j e f l}
  {tag : GridIndex (deg j) ↪ Word (e/2)}
  {word : R → I} {row : R → Cuts.State (deg j)}

theorem row_moment (hc : MaskTagCorrelation l mul c) (onto : Function.Surjective π)
    (he : e ≤ 2*f*l) (room : Fintype.card (GridIndex (deg j)) + 1 ≤ 2^(e/2))
    (wide : 318*(deg j:ℝ) ≤ tagSlack*e) (ha : 0 < P.addr)
    (hk : IndexRange n (deg j)) (hd : d ≤ 3*deg j) (hμ : 0 < μ) (hm : μ ≤ 1/2)
    (rate : (2:ℝ)^deg j * μ ≤ deg j) {B : Bins R j e f l d}
    (hb : ∀ u v i, ((B u v i).card : ℝ) = μ * 2^d)
    (hp : Source p 0) (hq : Source q 0)
    (sep : ∀ r s, word r = word s → row r = row s → r = s)
    (size : Fintype.card R ≤ n^9) (F : X → I → Word n) (L : Y → I → Word n)
    (short : Finset (BoardCell R j) → Prop) :
    energy p q (fun x y => Function.Injective (F x + L y))
      (rowScore mul c π P tag word row F L p q B short μ) ≤
      6 * Fintype.card (I → I) * ((1-μ)^(2^deg j))^Fintype.card R := by
  let u := panelView P word row F
  let v := panelView P word row L
  let W (s t : R → Panel j e f l) (x : X) (y : Y) :=
    fixedScore mul c π (freeze p u s) (freeze q v t) (cellView P word F)
      (cellView P word L) (cellTag tag row) (B s t) short μ (x,y)
  refine energy_average hp hq u v _ W _ fun s t => ?_
  obtain ⟨hsize,hroom⟩ := cell_size hk size
  rw [gridCard] at room
  refine le_trans (moment hc onto he (hroom.trans room) wide hk hd hμ hm rate (hb s t)
    (freeze_source hp u s) (freeze_source hq v t)
    hsize (collision_count P ha tag word row sep F L size) short) ?_
  simp only [Cell,Fintype.card_lex,Fintype.card_prod,Cuts.State,Fintype.card_fin]
  rw [mul_comm (Fintype.card R),pow_mul]
  exact le_of_eq (by ring)

end PolylogExtractors.Mosaic.Joint

end

/-! ## The second moment of the actual retained score -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K]
  [LinearOrder R] [LinearOrder I] [Fintype I] [Fintype X] [Fintype Y]
  {j e f l n s h : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {word : R → I} {row : R → Cuts.State (deg j)}

theorem Regime.moment (r : Regime P M n s)
    (hp : Source p 0) (hq : Source q 0) (F : X → I → Word n) (L : Y → I → Word n)
    (sep : ∀ i k, word i = word k → row i = row k → i = k)
    (budget : 6 * (Fintype.card (I → I) : ℝ) ≤ (2:ℝ)^h)
    (U : Finset R) (small : U.card ≤ n^9) :
    energy p q (fun x y => Function.Injective (F x + L y))
      (outcome P M s word row F L p q U) ≤ (2:ℝ)^h * emptyRate (deg j) s ^ U.card := by
  have hs : 1 ≤ s := (le_trans (by decide) r.hk.width).trans r.low
  have hj : 4 ≤ deg j := le_trans (by decide) r.hk.width
  have size := r.hk.normalizer r.high
  have us : Fintype.card U ≤ n^9 := by rwa [Fintype.card_coe]
  have inj : ∀ i k, inside word U i = inside word U k →
      inside row U i = inside row U k → i = k :=
    fun i k a b => Subtype.ext (sep _ _ a b)
  have key := row_moment (tag := M.tag) r.mask r.onto r.good.width r.good.room r.wide
    r.addr r.hk (by rfl : 3*deg j ≤ 3*deg j) r.spec.pos r.spec.small r.spec.upper
    (bins_size M row U hs hj size) hp hq inj us F L (fun _ => True)
  rw [Fintype.card_coe,← r.spec.eq] at key
  exact key.trans (mul_le_mul_of_nonneg_right budget (pow_nonneg r.spec.positive.le _))

end PolylogExtractors.Mosaic.Joint

end

/-! ## Cost of a missed batch under a fixed conditional law -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {X Y R : Type} [Fintype X] [Fintype Y] [LinearOrder R]
  {p : X → ℝ} {q : Y → ℝ} {D E : X → Y → Prop}
  {m h Q : ℕ} {π : ℝ}

@[expose] def batchPenalty (π : ℝ) (h Q m : ℕ) :=
  4 * (2:ℝ)^h * 4^Q * π^(Q-3*m)

omit [LinearOrder R] in
theorem restricted_moment (hp : Source p 0) (hq : Source q 0)
    (π0 : 0 ≤ π) (π1 : π ≤ 1) (S : Finset R) (hc : S.card = Q)
    (W : Finset R → X → Y → ℝ)
    (moment : ∀ U ⊆ S, energy p q D (W U) ≤ (2:ℝ)^h * π^U.card)
    (force : ∀ x y, D x y → E x y →
      1/4 ≤ (2:ℝ)^Q * ∑ U ∈ largeParts S m, W U x y ^ 2) :
    chance p q (fun x y => D x y ∧ E x y) ≤ batchPenalty π h Q m := by
  let A := largeParts S m
  have cost : ∑ U ∈ A, energy p q D (W U) ≤ (2:ℝ)^Q * (2^h * π^(Q-3*m)) := by
    have card : A.card ≤ 2^Q := (card_filter_le _ _).trans_eq (by rw [card_powerset,hc])
    refine le_trans (b := ∑ _U ∈ A, (2:ℝ)^h * π^(Q-3*m)) ?_ ?_
    · refine sum_le_sum fun U hu => ?_
      obtain ⟨sub,large⟩ := mem_filter.mp hu
      exact (moment U (mem_powerset.mp sub)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one π0 π1 (by omega)) (by positivity))
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity)
  have eq : 4 * (2:ℝ)^Q * (2^Q * (2^h * π^(Q-3*m))) = batchPenalty π h Q m := by
    unfold batchPenalty
    rw [show (4:ℝ)^Q = 2^Q * 2^Q by rw [← mul_pow]; norm_num]
    ring
  rw [← eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cost (by positivity))
  unfold chance energy
  rw [sum_comm (s := A),mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sum,mul_left_comm,sum_comm (s := A)]
  apply mul_le_mul_of_nonneg_left _ (hp.1 x)
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_sum,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hq.1 y)
  by_cases hd : D x y
  · simp only [hd,ite_true,true_and]
    split
    · next he =>
        rw [mul_assoc]
        exact (show (1:ℝ) ≤ 4*(1/4) by norm_num).trans
          (mul_le_mul_of_nonneg_left (force x y hd he) (by norm_num))
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  simp [hd]

end PolylogExtractors.Mosaic.Joint

end

/-! ## An empty batch without either side's certificate -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K] [LinearOrder I] [Fintype I]
  [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l n s h m : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {word : R → I} {row : R → Cuts.State (deg j)}
  {F : X → I → Word n} {L : Y → I → Word n} {S : Finset R}

@[expose] def fallback (P : FoldLayout j e f l) (M : Engine K (deg j) e f l)
    (s m : ℕ) (word : R → I) (row : R → Cuts.State (deg j))
    (F : X → I → Word n) (L : Y → I → Word n) (p : X → ℝ) (q : Y → ℝ)
    (S : Finset R) (x : X) (y : Y) :=
  Function.Injective (F x + L y) ∧ blank P M s word row F L S x y ∧
    ¬ poorSample P p F word row S m x ∧ ¬ poorSample P q L word row S m y

theorem Regime.fallback_bound (r : Regime P M n s)
    (g : Margins n (deg j) s (Fintype.card I) h) (hp : Source p 0) (hq : Source q 0)
    (F : X → I → Word n) (L : Y → I → Word n)
    (sep : ∀ i k, word i = word k → row i = row k → i = k)
    (hm : 0 < m) (size : batch m ≤ n^8) (hs : S.card = batch m) :
    chance p q (fallback P M s m word row F L p q S) ≤
      batchPenalty (emptyRate (deg j) s) h (batch m) m := by
  have budget : 6 * (Fintype.card (I → I) : ℝ) ≤ (2:ℝ)^h := by
    rw [Fintype.card_fun]
    exact g.functions
  have small := hs.trans_le size
  have room := g.room hm
  rw [← hs] at room
  unfold fallback
  refine restricted_moment hp hq r.spec.positive.le (r.spec.half.trans (by norm_num)) S hs
    (outcome P M s word row F L p q) ?_ ?_
  · intro U sub
    have n0 := r.hk.large
    exact r.moment hp hq F L sep budget U
      ((card_le_card sub).trans (small.trans (Nat.pow_le_pow_right (by omega) (by decide))))
  rintro x y _ ⟨miss,left,right⟩
  rw [← hs]
  exact r.retain small room miss left right

end PolylogExtractors.Mosaic.Joint

end

/-! ## One matching record determines the removed factors -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {A R X Y : Type} [DecidableEq R] [Fintype Y]
  {M : R → X → Y → ℂ} {valid : X → Y → Prop} {m b : ℕ} {B : Finset R}

@[expose] def matchExists (W : Finset A) (D : A → X → Prop) (x : X) :=
  ∃ a ∈ W, D a x

@[expose] def selected (W : Finset A) (D : A → X → Prop) (a : A) (x : X) :=
  ∃ h : matchExists W D x, h.choose = a

theorem selected_unique {W : Finset A} {D : A → X → Prop} {a b : A} {x : X}
    (ha : selected W D a x) (hb : selected W D b x) : a = b := by
  obtain ⟨h,rfl⟩ := ha
  exact hb.choose_spec

theorem selected_true {W : Finset A} {D : A → X → Prop} {a : A} {x : X}
    (ha : selected W D a x) : D a x := by
  obtain ⟨h,rfl⟩ := ha
  exact h.choose_spec.2

theorem route_step (W : Finset A) (U : A → Finset R)
    (L : A → X → Prop) (D : A → Y → Prop)
    (left : A → X → ℂ) (right : A → Y → ℂ)
    (cost : W.card ≤ 2^b) (parts : ∀ a ∈ W, U a ⊆ B ∧ m ≤ (U a).card)
    (unique : ∀ x y a c, L a x → D a y → L c x → D c y → a = c)
    (cover : ∀ x y, valid x y → (∏ i ∈ B, M i x y) ≠ 0 → ∃ a ∈ W, L a x ∧ D a y)
    (ev : ∀ x y a, a ∈ W → L a x → D a y → left a x * right a y = ∏ i ∈ U a, M i x y) :
    Step M valid B m b := by
  let u (a : A) (x : X) := if L a x then left a x else 0
  let v (a : A) (y : Y) := if D a y then right a y else 0
  refine ⟨A,W,U,fun a x y => u a x * v a y,cost,
    fun a ha => ⟨(parts a ha).1,(parts a ha).2,Price.sep _ _⟩,?_⟩
  intro S sub x y ok
  by_cases h : ∃ a ∈ W, L a x ∧ D a y
  · obtain ⟨a,ha,hl,hd⟩ := h
    rw [sum_eq_single_of_mem a ha]
    · dsimp only
      rw [show u a x = left a x from ite_eq_left hl,
        show v a y = right a y from ite_eq_left hd,ev x y a ha hl hd,mul_comm]
      exact prod_sdiff ((parts a ha).1.trans sub)
    intro c _ ne
    by_cases hc : L c x
    · have hn : ¬ D c y := fun e => ne (unique x y c a hc e hl hd)
      simp [v,hn]
    simp [u,hc]
  have zero := not_ne_iff.mp (mt (cover x y ok) h)
  rw [← prod_sdiff sub,zero,mul_zero]
  refine sum_eq_zero fun a ha => ?_
  by_cases hl : L a x
  · have hn : ¬ D a y := fun e => h ⟨a,ha,hl,e⟩
    simp [v,hn]
  simp [u,hl]

end PolylogExtractors.Mosaic.Joint

end

/-! ## Choose a certificate on the left when available, then try the right -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {A C R X Y : Type} [DecidableEq R] [Fintype Y]
  {M : R → X → Y → ℂ} {valid : X → Y → Prop} {m b : ℕ} {B : Finset R}

theorem two_routes (W : Finset A) (V : Finset C) (S : A → Finset R) (T : C → Finset R)
    (L : A → X → Prop) (D : C → Y → Prop)
    (left : C → X → ℂ) (right : A → Y → ℂ)
    (costL : W.card ≤ 2^b) (costR : V.card ≤ 2^b)
    (partsL : ∀ a ∈ W, S a ⊆ B ∧ m ≤ (S a).card)
    (partsR : ∀ c ∈ V, T c ⊆ B ∧ m ≤ (T c).card)
    (cover : ∀ x y, valid x y → (∏ i ∈ B, M i x y) ≠ 0 →
      matchExists W L x ∨ matchExists V D y)
    (evL : ∀ x y a, a ∈ W → L a x → right a y = ∏ i ∈ S a, M i x y)
    (evR : ∀ x y c, c ∈ V → D c y → left c x = ∏ i ∈ T c, M i x y) :
    Step M valid B m (b+1) := by
  let l : A ⊕ C → X → Prop :=
    Sum.elim (selected W L) (fun _ x => ¬ matchExists W L x)
  let d : A ⊕ C → Y → Prop :=
    Sum.elim (fun _ _ => True) (selected V D)
  refine route_step (W.disjSum V) (Sum.elim S T) l d (Sum.elim (fun _ _ => 1) left)
    (Sum.elim right (fun _ _ => 1)) ?_ ?_ ?_ ?_ ?_
  · rw [card_disjSum,pow_succ,mul_two]
    exact Nat.add_le_add costL costR
  · rintro (a|c) hz
    · exact partsL a (inl_mem_disjSum.mp hz)
    exact partsR c (inr_mem_disjSum.mp hz)
  · rintro x y (a|c) (a'|c') ha hd ha' hd'
    · exact congrArg Sum.inl (selected_unique ha ha')
    · exact False.elim (ha' (Exists.choose ha))
    · exact False.elim (ha (Exists.choose ha'))
    exact congrArg Sum.inr (selected_unique hd hd')
  · intro x y good nz
    by_cases h : matchExists W L x
    · exact ⟨.inl h.choose,inl_mem_disjSum.mpr h.choose_spec.1,⟨h,rfl⟩,trivial⟩
    have g := (cover x y good nz).resolve_left h
    exact ⟨.inr g.choose,inr_mem_disjSum.mpr g.choose_spec.1,h,⟨g,rfl⟩⟩
  rintro x y (a|c) hz hl hd
  · exact (one_mul _).trans (evL x y a (inl_mem_disjSum.mp hz) (selected_true hl))
  exact (mul_one _).trans (evR x y c (inr_mem_disjSum.mp hz) (selected_true hd))

end PolylogExtractors.Mosaic.Joint

end

/-! ## Local labels are enough to remove a certified set of factors -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {R Z X Y : Type} [DecidableEq R] [Fintype Y] {B : Finset R}
  {m b : ℕ} {valid : X → Y → Prop}

@[expose] def labelCover (F : X → R → Z) (B : Finset R) (m b : ℕ) (event : X → Prop) :=
  ∃ W : Finset (Finset R × (R → Z)), W.card ≤ 2^b ∧
    (∀ z ∈ W, z.1 ⊆ B ∧ m ≤ z.1.card) ∧
    ∀ x, event x → ∃ z ∈ W, ∀ i ∈ z.1, F x i = z.2 i

theorem cover_step (M : R → Z → Z → ℂ)
    {F : X → R → Z} {L : Y → R → Z} {left : X → Prop} {right : Y → Prop}
    (hl : labelCover F B m b left) (hr : labelCover L B m b right)
    (h : ∀ x y, valid x y → (∏ i ∈ B, M i (F x i) (L y i)) ≠ 0 → left x ∨ right y) :
    Step (fun i x y => M i (F x i) (L y i)) valid B m (b+1) := by
  obtain ⟨W,hW,partW,selW⟩ := hl
  obtain ⟨V,hV,partV,selV⟩ := hr
  refine two_routes W V Prod.fst Prod.fst
    (fun z x => ∀ i ∈ z.1, F x i = z.2 i) (fun z y => ∀ i ∈ z.1, L y i = z.2 i)
    (fun z x => ∏ i ∈ z.1, M i (F x i) (z.2 i))
    (fun z y => ∏ i ∈ z.1, M i (z.2 i) (L y i)) hW hV partW partV ?_ ?_ ?_
  · exact fun x y ok nz => (h x y ok nz).imp (selW x) (selV y)
  · intro x y z _ eq
    exact prod_congr rfl fun i hi => congrArg (fun w => M i w (L y i)) (eq i hi).symm
  intro x y z _ eq
  exact prod_congr rfl fun i hi => congrArg (M i (F x i)) (eq i hi).symm

end PolylogExtractors.Mosaic.Joint

end

/-! ## A short list of inputs at a fixed history, without an entropy assumption -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Amplify Boxes Tower

variable {X A : Type} [Fintype X] {j n l r b h : ℕ} {c : ℝ} {p : X → ℝ}

/-- For every history set, list the input words with many failures.
A null history admits no failures. -/
theorem capCandidates (hp : Source p 0) (S : Finset X) (v : X → Word n)
    (u : Cuts.State (deg j) → X → A)
    (eq : ∀ i x y, u i x = u i y ↔ Folded.project j l r (indexWord i) (v x) =
      Folded.project j l r (indexWord i) (v y))
    (budget : Folded.Budget n j l r b h) (cap : 1/(2:ℝ)^b ≤ c) :
    ∃ W : Finset (Word n), W.card ≤ 2^(r*l) ∧ ∀ x,
      h < (univ.filter fun i => ¬ labelCap p S (u i) c x).card → v x ∈ W := by
  by_cases pos : 0 < wt p S
  · let D (t : Word (deg j)) := Net.heavy (Boxes.cond p S) b
      (fun x => Folded.project j l r t (v x))
    refine ⟨_,budget.lists D (fun _ => Net.short (is_source hp.1 pos) _ _),?_⟩
    intro x bad
    refine mem_filter.mpr ⟨mem_univ _,bad.trans_le ?_⟩
    rw [← card_image_of_injective _ (indexWord_inj (deg j))]
    refine card_le_card (image_subset_iff.mpr ?_)
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    have hit : wt p S * c < wt p (S.filter fun y => u i y = u i x) :=
      lt_of_not_ge (mem_filter.mp hi).2
    refine lt_of_le_of_lt cap ?_
    unfold marginalLaw
    rw [@restrict_test X _ p S (fun y => Folded.project j l r (indexWord i) (v y) =
      Folded.project j l r (indexWord i) (v x)) (fun _ => Classical.propDecidable _),
      lt_div_iff₀ pos,mul_comm c]
    refine hit.trans_eq (congrArg (wt p) ?_)
    ext y
    simp only [mem_filter,eq]
  have zero := le_antisymm (le_of_not_gt pos) (nn hp.1 S)
  refine ⟨∅,by simp,?_⟩
  intro x bad
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_le h |>.trans_lt bad)
  apply False.elim
  apply (mem_filter.mp hi).2
  unfold labelCap
  rw [zero,zero_mul]
  exact (up hp.1 (filter_subset _ S)).trans_eq zero

end PolylogExtractors.Mosaic.Joint

end
