module

public import PEMultiPickLaw

public section
noncomputable section

/-! # Summing restrictions to batches failing on one common side -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Boxes

variable {R X Y : Type} [Fintype R] [Fintype X] [Fintype Y]
  {p : X → ℝ} {q : Y → ℝ} {A v : ℕ} {δ : ℝ}

theorem chance_hold (hp : Source p 0) (q : Y → ℝ) (S : Finset X) (E : X → Y → Prop) :
    chance p q (fun x y => x ∈ S ∧ E x y) = wt p S * chance (hold p S) q E := by
  unfold chance
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_assoc,← hold_point hp S x]
  by_cases hx : x ∈ S <;> simp [hx]

@[expose] def failSet (bad : R → X → Prop) (S : Finset R) :=
  univ.filter fun x => ∀ i ∈ S, bad i x

theorem fail_mass (hp : Source p 0) (bad : R → X → Prop) (v : ℕ)
    (few : ∀ x, (univ.filter fun i => bad i x).card ≤ A) :
    ∑ S ∈ powersetCard v univ, wt p (failSet bad S) ≤ (A:ℝ)^v := by
  simp only [wt,failSet,sum_filter]
  rw [sum_comm]
  have eq : (A:ℝ)^v = ∑ x, p x * (A:ℝ)^v := by rw [← sum_mul,hp.2.1,one_mul]
  rw [eq]
  refine sum_le_sum fun x _ => ?_
  let V := univ.filter fun i => bad i x
  have filt : ((powersetCard v univ).filter fun S => ∀ i ∈ S, bad i x) = powersetCard v V := by
    ext S
    simp only [mem_filter,mem_powersetCard,subset_univ,true_and,V]
    constructor
    · exact fun h => ⟨fun i hi => mem_filter.mpr ⟨mem_univ _,h.2 i hi⟩,h.1⟩
    exact fun h => ⟨h.2,fun i hi => (mem_filter.mp (h.1 hi)).2⟩
  rw [← sum_filter,filt,sum_const,card_powersetCard,nsmul_eq_mul,mul_comm]
  have h : V.card.choose v ≤ A^v := by
    by_cases hv : v = 0
    · simp [hv]
    exact (Nat.choose_le_sub_pow V.card v).trans (Nat.pow_le_pow_left
      ((show V.card+1-v ≤ V.card by omega).trans (few x)) v)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (hp.1 x)

theorem sum_restrictions (hp : Source p 0) (hq : Source q 0)
    (bad : R → X → Prop) (E : Finset R → X → Y → Prop) (pos : 0 ≤ δ)
    (few : ∀ x, (univ.filter fun i => bad i x).card ≤ A)
    (cost : ∀ S : Finset R, S.card = v → chance (hold p (failSet bad S)) q (E S) ≤ δ) :
    chance p q (fun x y => ∃ S ∈ powersetCard v univ, x ∈ failSet bad S ∧ E S x y) ≤
      (A:ℝ)^v * δ := by
  let D (S : Finset R) (x : X) (y : Y) := x ∈ failSet bad S ∧ E S x y
  let V := powersetCard v (univ : Finset R)
  have mass : ∑ S ∈ V, chance p q (D S) ≤ (A:ℝ)^v * δ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (fail_mass hp bad v few) pos)
    rw [sum_mul]
    refine sum_le_sum fun S hS => ?_
    exact (chance_hold hp q _ (E S)).trans_le
      (mul_le_mul_of_nonneg_left (cost S (mem_powersetCard.mp hS).2) (nn hp.1 _))
  refine le_trans ?_ mass
  unfold chance
  rw [sum_comm (s := V)]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sum,sum_comm (s := V)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) (hp.1 x)
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hq.1 y)
  have nn' (S : Finset R) (_ : S ∈ V) : (0:ℝ) ≤ @ite ℝ (D S x y) (propDecidable _) 1 0 :=
    by split <;> simp
  split
  · next h =>
      obtain ⟨S,hS,e⟩ := h
      have h' := single_le_sum nn' hS
      rw [ite_eq_left (show D S x y from e)] at h'
      exact h'
  exact sum_nonneg nn'

end PolylogExtractors.Mosaic.Joint

end

/-! ## Choose the law separately for each numerical batch -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K] [LinearOrder I] [Fintype I]
  [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l n s h m : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {word : R → I} {row : R → Cuts.State (deg j)}
  {F : X → I → Word n} {L : Y → I → Word n} {S : Finset R}

@[expose] def sideError (P : FoldLayout j e f l) (M : Engine K (deg j) e f l)
    (s m : ℕ) (word : R → I) (row : R → Cuts.State (deg j)) (F : X → I → Word n)
    (L : Y → I → Word n) (left : Finset R → X → ℝ) (right : Finset R → Y → ℝ)
    (bad : R → X → Y → Prop) (x : X) (y : Y) :=
  ∃ S ∈ powersetCard (batch m) (univ : Finset R), (∀ i ∈ S, bad i x y) ∧
    fallback P M s m word row F L (left S) (right S) S x y

omit [LinearOrder I] in
theorem Regime.side_cost (r : Regime P M n s)
    (g : Margins n (deg j) s (Fintype.card I) h)
    {left : Finset R → X → ℝ} {right : Finset R → Y → ℝ}
    (hl : ∀ S, Source (left S) 0) (hr : ∀ S, Source (right S) 0)
    (F : X → I → Word n) (L : Y → I → Word n)
    (word : R → I) (row : R → Cuts.State (deg j)) (size : batch m ≤ n^8)
    (bad : R → X → Y → Prop) {valid : X → Y → Prop}
    (dis : ∀ x y, valid x y → Function.Injective (F x + L y))
    (ok : ∀ x y, valid x y → ¬ sideError P M s m word row F L left right bad x y)
    {D : ℕ} (pool : ∀ U : Finset R, U.card < batch m → pricedOn valid D
      (fun x y => ∏ i ∈ U, clearOn P M s row i (F x (word i)) (L y (word i))))
    (k : ℕ) (S : Finset R) (hs : S.card < batch m + k*m)
    (free : ∀ U : Finset R, Price 0 (fun x y =>
      if U = S.filter (fun i => bad i x y) then 1 else 0)) :
    pricedOn valid (S.card + (k * (quoteBits (deg j) e f l (batch m) + 1) + D))
      (fun x y => ∏ i ∈ S, if bad i x y then
        clearOn P M s row i (F x (word i)) (L y (word i)) else 1) := by
  refine filter_price (M := fun i x y => clearOn P M s row i (F x (word i)) (L y (word i)))
    S free ?_
  intro U sub
  refine patch (q := batch m) ?_ ?_ k U ((card_le_card sub).trans_lt hs)
  · intro T ht
    obtain ⟨A,cost,eq⟩ := pool T ht
    exact ⟨A,cost,fun x y h _ => eq x y h⟩
  intro B hb
  have he := hb.trans_le size
  have eq := congrArg (fun u => quoteBits (deg j) e f l u + 1) hb
  rw [← show quoteBits (deg j) e f l B.card + 1 = _ from eq]
  refine r.certificate g (hl B) (hr B) F L word row he (fun x y h => dis x y h.1) ?_
  exact fun x y h a =>
    ok x y h.1 ⟨B,mem_powersetCard.mpr ⟨subset_univ _,hb⟩,h.2,a⟩

end PolylogExtractors.Mosaic.Joint

end

/-! ## One-sided restrictions for both orientations of a batch -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K] [LinearOrder I] [Fintype I]
  [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l n s h m : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {word : R → I} {row : R → Cuts.State (deg j)}
  {F : X → I → Word n} {L : Y → I → Word n} {S : Finset R}

@[expose] def restricted (p : X → ℝ) (bad : R → X → Prop) (S : Finset R) :=
  hold p (failSet bad S)

@[expose] def errorL (P : FoldLayout j e f l) (M : Engine K (deg j) e f l)
    (s m : ℕ) (word : R → I) (row : R → Cuts.State (deg j)) (F : X → I → Word n)
    (L : Y → I → Word n) (p : X → ℝ) (q : Y → ℝ) (bad : R → X → Prop) :=
  sideError P M s m word row F L (restricted p bad) (fun _ => q) (fun i x _ => bad i x)

@[expose] def errorR (P : FoldLayout j e f l) (M : Engine K (deg j) e f l)
    (s m : ℕ) (word : R → I) (row : R → Cuts.State (deg j)) (F : X → I → Word n)
    (L : Y → I → Word n) (p : X → ℝ) (q : Y → ℝ) (bad : R → Y → Prop) :=
  sideError P M s m word row F L (fun _ => p) (restricted q bad) (fun i _ y => bad i y)

theorem Regime.massL (r : Regime P M n s) (g : Margins n (deg j) s (Fintype.card I) h)
    (hp : Source p 0) (hq : Source q 0)
    (F : X → I → Word n) (L : Y → I → Word n)
    (sep : ∀ i k, word i = word k → row i = row k → i = k)
    (hm : 0 < m) (size : batch m ≤ n^8) {A : ℕ} (bad : R → X → Prop)
    (few : ∀ x, (univ.filter fun i => bad i x).card ≤ A) :
    chance p q (errorL P M s m word row F L p q bad) ≤
      (A:ℝ)^(batch m)*batchPenalty (emptyRate (deg j) s) h (batch m) m := by
  have he := r.spec.positive
  let E (S : Finset R) := fallback P M s m word row F L (restricted p bad S) q S
  refine le_trans (chance_mono hp hq ?_) (sum_restrictions hp hq bad E
    (by unfold batchPenalty; positivity) few ?_)
  · rintro x y ⟨S,hS,left,err⟩
    exact ⟨S,hS,by simpa only [failSet,mem_filter,mem_univ,true_and] using left,err⟩
  exact fun _ hs => r.fallback_bound g (hold_source hp _) hq F L sep hm size hs

theorem Regime.massR (r : Regime P M n s) (g : Margins n (deg j) s (Fintype.card I) h)
    (hp : Source p 0) (hq : Source q 0)
    (F : X → I → Word n) (L : Y → I → Word n)
    (sep : ∀ i k, word i = word k → row i = row k → i = k)
    (hm : 0 < m) (size : batch m ≤ n^8) {A : ℕ} (bad : R → Y → Prop)
    (few : ∀ y, (univ.filter fun i => bad i y).card ≤ A) :
    chance p q (errorR P M s m word row F L p q bad) ≤
      (A:ℝ)^(batch m)*batchPenalty (emptyRate (deg j) s) h (batch m) m := by
  have he := r.spec.positive
  let E (S : Finset R) (y : Y) (x : X) :=
    fallback P M s m word row F L p (restricted q bad S) S x y
  rw [chance_swap]
  refine le_trans (chance_mono hq hp ?_) (sum_restrictions hq hp bad E
    (by unfold batchPenalty; positivity) few ?_)
  · rintro y x ⟨S,hS,right,err⟩
    exact ⟨S,hS,by simpa only [failSet,mem_filter,mem_univ,true_and] using right,err⟩
  intro S hs
  rw [chance_swap]
  exact r.fallback_bound g hp (hold_source hq _) F L sep hm size hs

end PolylogExtractors.Mosaic.Joint

end

/-! ## Pay for the two orientations under their original laws -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K] [LinearOrder I] [Fintype I]
  [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l n s h m : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {word : R → I} {row : R → Cuts.State (deg j)}
  {F : X → I → Word n} {L : Y → I → Word n} {S : Finset R}

@[expose] def rowLimit (n a : ℕ) := n^9 * exceptions a

theorem Regime.discount (r : Regime P M n s) {T : ℕ} (g : Margins n (deg j) s T h)
    (hm : m = smallKeep (deg j) h) :
    (rowLimit n (deg j) : ℝ)^batch m *
      batchPenalty (emptyRate (deg j) s) h (batch m) m ≤ 1/(2:ℝ)^(40*h) := by
  have hn := g.index.large
  have ht : n^9 * (400*s) ≤ n^20 := by
    have z : 400*s ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul (by omega) g.high
    refine (Nat.mul_le_mul_left _ z).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have le := g.index.charge ht (p := emptyRate (deg j) s) (by exact_mod_cast r.spec.last)
  have cap : rowLimit n (deg j) ≤ 2^deg j := by
    have b := (Nat.pow_le_pow_right (show 0 < n by omega) (by decide : 9 ≤ 20)).trans
      g.index.reserve
    refine (Nat.mul_le_mul_right (exceptions (deg j)) b).trans ?_
    rw [mul_comm,← g.index.identity]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  exact Joint.discount (Nat.cast_nonneg _) r.spec.positive.le le (by exact_mod_cast cap)
    ((Nat.mul_le_mul_right _ (by decide : 3 ≤ 6)).trans (batch_reserve _)) (g.saving hm)

@[expose] def incorrect (P : FoldLayout j e f l) (M : Engine K (deg j) e f l)
    (s m : ℕ) (word : R → I) (row : R → Cuts.State (deg j))
    (F : X → I → Word n) (L : Y → I → Word n) (p : X → ℝ) (q : Y → ℝ)
    (A : R → X → Prop) (B : R → Y → Prop) (x : X) (y : Y) :=
  errorL P M s m word row F L p q A x y ∨ errorR P M s m word row F L p q B x y

theorem Regime.incorrect_bound (r : Regime P M n s)
    (g : Margins n (deg j) s (Fintype.card I) h) (hp : Source p 0) (hq : Source q 0)
    (F : X → I → Word n) (L : Y → I → Word n)
    (sep : ∀ i k, word i = word k → row i = row k → i = k)
    (hm : m = smallKeep (deg j) h) (A : R → X → Prop) (B : R → Y → Prop)
    (fewA : ∀ x, (univ.filter fun i => A i x).card ≤ rowLimit n (deg j))
    (fewB : ∀ y, (univ.filter fun i => B i y).card ≤ rowLimit n (deg j)) :
    chance p q (incorrect P M s m word row F L p q A B) ≤ 2/(2:ℝ)^(40*h) := by
  have pos : 0 < m := by rw [hm]; unfold smallKeep pivotCount; positivity
  have size : batch m ≤ n^8 := by rw [hm]; exact g.little.trans g.big
  have u := (r.massL g hp hq F L sep pos size A fewA).trans (r.discount g hm)
  have v := (r.massR g hp hq F L sep pos size B fewB).trans (r.discount g hm)
  refine (chance_add hp hq _ _).trans ((add_le_add u v).trans_eq ?_)
  rw [← add_div,one_add_one_eq_two]

end PolylogExtractors.Mosaic.Joint

end

/-! ## Split failures into a short list and a small set of positions -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K] [LinearOrder I] [Fintype I]
  [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l n s h m : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {word : R → I} {row : R → Cuts.State (deg j)}
  {F : X → I → Word n} {L : Y → I → Word n} {S : Finset R}

open Amplify

@[expose] def trip (P : FoldLayout j e f l) (word : R → I) (row : R → Cuts.State (deg j))
    (F : X → I → Word n) (p : X → ℝ) (T : Finset R) (i : R) (x : X) :=
  ¬ ready (pass P word row F p x) T i

omit [Fintype R] [Fintype I] [LinearOrder I] in
theorem trip_iff (P : FoldLayout j e f l) (word : R → I) (row : R → Cuts.State (deg j))
    (F : X → I → Word n) (p : X → ℝ) (T : Finset R) (i : R) (x : X) :
    trip P word row F p T i x ↔ ¬ panelPass p
      (readPanels P word row F T (disclose P word row F T x) (before T i)) P
      (fun y => F y (word i)) x (row i) := by
  rw [readPanels_eq _ _ _ _ T (before T i) (filter_subset _ _)]
  unfold trip ready pass rowChecks
  rw [Fintype.card_fin]
  unfold steps markTest panelPass
  dsimp only
  apply not_congr
  apply and_congr
  · apply Iff.of_eq
    apply congrArg (fun U => labelCap p U
      (fun y b => (P.panel (bundleCount (deg j)) (row i) (F y (word i)) b).1)
      (bundleBound (bundleCount (deg j)) e) x)
    ext y
    simp only [mem_filter]
    rfl
  apply Iff.of_eq
  apply congrArg (fun U => labelCap p U
    (fun y b => (P.panel (bundleCount (deg j)) (row i) (F y (word i)) b).2)
    (bundleBound (bundleCount (deg j)) (2*f*l)) x)
  ext y
  simp only [mem_filter]
  rfl

theorem threshold_count {n a c T : ℕ} (g : IndexRange n a)
    (ht : T ≤ n) (u : c < pivotCount a h) (cap : h ≤ n^3) :
    (c+1)*T*(2*exceptions a) ≤ rowLimit n a := by
  have hn := g.large
  have k := Nat.div_le_self h a
  unfold pivotCount at u
  have a1 : c+1 ≤ n^4 := by
    have lt := Nat.pow_lt_pow_right (show 1 < n by omega) (by decide : 3 < 4)
    omega
  unfold rowLimit
  rw [← mul_assoc]
  refine Nat.mul_le_mul_right _ ((Nat.mul_le_mul (Nat.mul_le_mul a1 ht)
    (show 2 ≤ n by omega)).trans ?_)
  rw [← pow_succ,← pow_succ]
  exact Nat.pow_le_pow_right (by omega) (by decide)

end PolylogExtractors.Mosaic.Joint

end

/-! ## A single disclosure for all the exceptional labels along a pivot list -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K] [LinearOrder I] [Fintype I]
  [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l n s h m : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {word : R → I} {row : R → Cuts.State (deg j)}
  {F : X → I → Word n} {L : Y → I → Word n} {S : Finset R}

open Amplify

@[expose] def unlisted (P : FoldLayout j e f l) (word : R → I)
    (row : R → Cuts.State (deg j)) (F : X → I → Word n) (p : X → ℝ) (T : Finset R)
    (W : Panels T j e f l → R → Finset (Word n)) (i : R) (x : X) :=
  trip P word row F p T i x ∧ F x (word i) ∉ W (disclose P word row F T x) i

structure Report (P : FoldLayout j e f l) (word : R → I)
    (row : R → Cuts.State (deg j)) (F : X → I → Word n) (p : X → ℝ) (T : Finset R) where
  names : Panels T j e f l → R → Finset (Word n)
  cost : ∀ z i, (names z i).card ≤ 2^(panelBits (deg j) e f l + 1)
  sparse : ∀ x, (univ.filter fun i => unlisted P word row F p T names i x).card ≤ rowLimit n (deg j)

omit [LinearOrder I] in
theorem Regime.report (r : Regime P M n s) (g : Margins n (deg j) s (Fintype.card I) h)
    (hp : Source p 0) (F : X → I → Word n)
    (sep : ∀ i k, word i = word k → row i = row k → i = k)
    (T : Finset R) (small : T.card < pivotCount (deg j) h) :
    Nonempty (Report P word row F p T) := by
  let V (z : Panels T j e f l) (U : Finset R) := readPanels P word row F T z U
  choose W cost key using fun z U (i : I) => r.panel_list hp (V z U) (fun x => F x i)
  refine ⟨fun z i => W z (before T i) (word i),fun z i => cost _ _ _,?_⟩
  intro x
  let z := disclose P word row F T x
  let D (U : Finset R) (i : I) := univ.filter fun k =>
    ¬ panelPass p (V z U) P (fun y => F y i) x k
  let E (U : Finset R) (i : I) := if F x i ∈ W z U i then ∅ else D U i
  have few (U : Finset R) (i : I) : (E U i).card ≤ 2*exceptions (deg j) := by
    unfold E
    split
    · simp
    next hn => exact le_of_not_gt (mt (key z U i x) hn)
  refine le_trans (fibre_count word row sep T _ E few ?_)
    (threshold_count g.index g.labels small g.cap)
  rintro i ⟨ht,hn⟩
  have ne : F x (word i) ∉ W z (before T i) (word i) := hn
  rw [show E (before T i) (word i) = _ from ite_eq_right ne]
  exact mem_filter.mpr ⟨mem_univ _,(trip_iff P word row F p T i x).mp ht⟩

end PolylogExtractors.Mosaic.Joint

end
