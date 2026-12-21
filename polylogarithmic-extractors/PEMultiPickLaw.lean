module

public import PEMultiPickPoorCover

public section
noncomputable section

/-! # Rank reduction when no batch needs the fallback -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K] [LinearOrder I] [Fintype I]
  [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l n s h m : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {word : R → I} {row : R → Cuts.State (deg j)}
  {F : X → I → Word n} {L : Y → I → Word n} {S : Finset R}

@[expose] def clearOn (P : FoldLayout j e f l) (M : Engine K (deg j) e f l)
    (s : ℕ) (row : R → Cuts.State (deg j)) (i : R) (a b : Word n) : ℂ :=
  if (M.readout (fineHit (deg j) s) P.labels P.labels).count a b (row i) = 0 then 1 else 0

omit [LinearOrder I] [Fintype R] in
theorem Regime.certificate (r : Regime P M n s)
    (g : Margins n (deg j) s (Fintype.card I) h) (hp : Source p 0) (hq : Source q 0)
    (F : X → I → Word n) (L : Y → I → Word n)
    (word : R → I) (row : R → Cuts.State (deg j)) (size : S.card ≤ n^8)
    {valid : X → Y → Prop} (dis : ∀ x y, valid x y → Function.Injective (F x + L y))
    (ok : ∀ x y, valid x y → ¬ fallback P M s m word row F L p q S x y) :
    Step (fun i x y => clearOn P M s row i (F x (word i)) (L y (word i))) valid S m
      (quoteBits (deg j) e f l S.card + 1) := by
  refine cover_step (clearOn P M s row) (r.poor_cover g hp F word row S m size)
    (r.poor_cover g hq L word row S m size) ?_
  intro x y h nz
  by_contra! hn
  refine ok x y h ⟨dis x y h,?_,hn⟩
  intro i hi
  by_contra ne
  apply nz
  apply prod_eq_zero hi
  exact ite_eq_right ne

end PolylogExtractors.Mosaic.Joint

end

/-! ## Using repeated row indices in the readout -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K] [LinearOrder I] [Fintype I]
  [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l n s h m : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {word : R → I} {row : R → Cuts.State (deg j)}
  {F : X → I → Word n} {L : Y → I → Word n} {S : Finset R}

@[expose] def measureRows (P : FoldLayout j e f l) (M : Engine K (deg j) e f l) (s : ℕ)
    (word : R → I) (row : R → Cuts.State (deg j)) (F : X → I → Word n) (L : Y → I → Word n) :
    Readout R (Cuts.State (deg j)) X Y (Panel j e f l) (Site e f l) :=
  let V := M.readout (fineHit (deg j) s) (P.labels (n := n)) P.labels
  { left := fun i x => V.left (row i) (F x (word i))
    right := fun i y => V.right (row i) (L y (word i))
    cell := fun i k x => V.cell (row i) k (F x (word i))
    other := fun i k y => V.other (row i) k (L y (word i))
    test := fun i => V.test (row i) }

@[expose] def measured (P : FoldLayout j e f l) (M : Engine K (deg j) e f l) (s : ℕ)
    (word : R → I) (row : R → Cuts.State (deg j)) (F : X → I → Word n) (L : Y → I → Word n)
    (i : R) (x : X) (y : Y) :=
  (M.readout (fineHit (deg j) s) P.labels P.labels).count (F x (word i)) (L y (word i)) (row i)

@[expose] def cutPrice (a e f l : ℕ) :=
  panelBits a e f l + cutoff a * (a+1+siteBits e f l)

omit [LinearOrder I] [Fintype I] [LinearOrder R] [Fintype R] in
theorem measured_cut (P : FoldLayout j e f l) (M : Engine K (deg j) e f l) (s : ℕ)
    (word : R → I) (row : R → Cuts.State (deg j))
    (F : X → I → Word n) (L : Y → I → Word n) (i : R) :
    Price (cutPrice (deg j) e f l) (fun x y =>
      (cut (cutoff (deg j)) (measured P M s word row F L i x y) : ℂ)) := by
  let : Fintype (Panel j e f l) := inferInstance
  have hj : Fintype.card (Cuts.State (deg j)) + 1 ≤ 2^(deg j+1) := by
    rw [Fintype.card_fin,pow_succ,mul_two]
    exact Nat.add_le_add_left (Nat.one_le_pow _ _ (by decide)) _
  exact (measureRows P M s word row F L).price (t := cutoff (deg j)) i hj
    (panel_size j e f l).le (site_card e f l).le

end PolylogExtractors.Mosaic.Joint

end

/-! ## Short lists for failure of the two panel caps -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

open Amplify Tower

variable {X K : Type} [Fintype X] [Field K] [Algebra (ZMod 2) K]
  {n j e f l s : ℕ} {P : FoldLayout j e f l} {p : X → ℝ}
  {M : Engine K (deg j) e f l}

@[expose] def panelPass (p : X → ℝ) (S : Finset X) (P : FoldLayout j e f l)
    (v : X → Word n) (x : X) (i : Cuts.State (deg j)) :=
  let d := bundleCount (deg j)
  labelCap p S (fun y b => (P.panel d i (v y) b).1) (bundleBound d e) x ∧
  labelCap p S (fun y b => (P.panel d i (v y) b).2) (bundleBound d (2*f*l)) x

theorem Regime.panel_list (r : Regime P M n s) (hp : Source p 0)
    (S : Finset X) (v : X → Word n) :
    ∃ W : Finset (Word n), W.card ≤ 2^(panelBits (deg j) e f l + 1) ∧
      ∀ x, 2*exceptions (deg j) < (univ.filter fun i => ¬ panelPass p S P v x i).card →
      v x ∈ W := by
  let d := bundleCount (deg j)
  let a (i : Cuts.State (deg j)) (x : X) (b : Fin d) := (P.panel d i (v x) b).1
  let z (i : Cuts.State (deg j)) (x : X) (b : Fin d) := (P.panel d i (v x) b).2
  obtain ⟨A,ha,key⟩ := capCandidates (l := d*P.addr) (r := P.stride) hp S v a
    (fun i x y => P.panel_addr i (v x) (v y)) r.ra (markBits_bound d e)
  obtain ⟨D,hd,val⟩ := capCandidates (l := d*P.data) (r := P.stride) hp S v z
    (fun i x y => P.panel_data i (v x) (v y)) r.rd (markBits_bound d (2*f*l))
  refine ⟨A ∪ D,?_,?_⟩
  · have aa := r.ra.output
    have dd := r.rd.output
    rw [P.widthA] at aa
    rw [P.widthD] at dd
    rw [pow_succ,mul_two,panelBits,siteBits,mul_add]
    exact (card_union_le _ _).trans (Nat.add_le_add
      (ha.trans (Nat.pow_le_pow_right (by decide) (aa.trans (Nat.le_add_right _ _))))
      (hd.trans (Nat.pow_le_pow_right (by decide) (dd.trans (Nat.le_add_left _ _)))))
  intro x bad
  have eq : (univ.filter fun i => ¬ panelPass p S P v x i) =
      (univ.filter fun i => ¬ (labelCap p S (a i) (bundleBound d e) x ∧
        labelCap p S (z i) (bundleBound d (2*f*l)) x)) := by
    exact filter_congr fun _ _ => Iff.rfl
  rw [eq] at bad
  have lt := bad.trans_le (fail_union (fun i => labelCap p S (a i) (bundleBound d e) x)
    (fun i => labelCap p S (z i) (bundleBound d (2*f*l)) x))
  by_contra no
  rw [mem_union,not_or] at no
  have a' := le_of_not_gt (mt (key x) no.1)
  have d' := le_of_not_gt (mt (val x) no.2)
  rw [two_mul] at lt
  exact (not_lt_of_ge (Nat.add_le_add a' d')) lt

end PolylogExtractors.Mosaic.Joint

end

/-! ## Counting prefixes of an ordered set and disjoint row fibres -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

open Amplify

variable {R I A X : Type} [LinearOrder R] [Fintype R] [Fintype I]
  {T : Finset R} {k : ℕ}

theorem prefix_count (T : Finset R) :
    (univ.image (before T)).card ≤ T.card+1 := by
  let U := univ.image (before T)
  have inj : Set.InjOn (@card R) ↑U := by
    intro u hu v hv eq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    rcases le_total i j with h|h
    · exact eq_of_subset_of_card_le
        (fun u hu => mem_filter.mpr ⟨(mem_filter.mp hu).1,lt_of_lt_of_le
          (mem_filter.mp hu).2 h⟩) eq.ge
    exact (eq_of_subset_of_card_le
      (fun u hu => mem_filter.mpr ⟨(mem_filter.mp hu).1,lt_of_lt_of_le
        (mem_filter.mp hu).2 h⟩) eq.le).symm
  rw [← card_image_of_injOn inj]
  refine (card_le_card (t := range (T.card+1)) ?_).trans_eq (card_range _)
  refine image_subset_iff.mpr ?_
  rintro _ h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact mem_range.mpr (Nat.lt_succ_of_le (card_filter_le _ _))

theorem fibre_count (word : R → I) (row : R → A)
    (sep : ∀ i j, word i = word j → row i = row j → i = j)
    (T : Finset R) (bad : R → Prop) (E : Finset R → I → Finset A)
    (small : ∀ U i, (E U i).card ≤ k)
    (sub : ∀ i, bad i → row i ∈ E (before T i) (word i)) :
    (univ.filter bad).card ≤ (T.card+1)*Fintype.card I*k := by
  let J := (univ.image (before T)) ×ˢ (univ : Finset I)
  let f (i : R) : (Finset R × I) × A := ((before T i,word i),row i)
  have inj : Function.Injective f := fun i j eq =>
    sep i j (congrArg (fun z => z.1.2) eq) (congrArg Prod.snd eq)
  let D (z : Finset R × I) := (E z.1 z.2).image fun a => (z,a)
  rw [← card_image_of_injective _ inj]
  refine le_trans (card_le_card (t := J.biUnion D) ?_) ?_
  · refine image_subset_iff.mpr fun i hi => ?_
    exact mem_biUnion.mpr ⟨(before T i,word i),mem_product.mpr
      ⟨mem_image_of_mem _ (mem_univ _),mem_univ _⟩,
      mem_image_of_mem _ (sub i (mem_filter.mp hi).2)⟩
  refine card_biUnion_le.trans ((sum_le_sum
    (fun z _ => show (D z).card ≤ k from card_image_le.trans (small _ _))).trans ?_)
  unfold J
  rw [sum_const,smul_eq_mul,card_product,card_univ]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (prefix_count T))

end PolylogExtractors.Mosaic.Joint

end

/-! ## Recovering the exact history for the next row from the disclosed panels -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

open Amplify Tower

variable {R I X : Type} [LinearOrder R] [Fintype X] {n j e f l : ℕ}

abbrev SiteIndex (R : Type) (a : ℕ) := Slot R (Cuts.State a) (BundleIndex a)
abbrev Panels (T : Finset R) (j e f l : ℕ) := T → Panel j e f l

@[expose] def atRow (row : R → Cuts.State (deg j)) (i : SiteIndex R (deg j)) :
    GridIndex (deg j) := ⟨row i.1,i.2⟩

@[expose] def unfoldRows (P : FoldLayout j e f l) (word : R → I) (row : R → Cuts.State (deg j))
    (F : X → I → Word n) (x : X) (i : SiteIndex R (deg j)) :=
  P.labels (F x (word i.1)) (atRow row i)

@[expose] def pass (P : FoldLayout j e f l) (word : R → I) (row : R → Cuts.State (deg j))
    (F : X → I → Word n) (p : X → ℝ) (x : X) :=
  rowChecks p (unfoldRows P word row F) x

@[expose] def disclose (P : FoldLayout j e f l) (word : R → I)
    (row : R → Cuts.State (deg j)) (F : X → I → Word n) (T : Finset R)
    (x : X) : Panels T j e f l :=
  panelView P (inside word T) (inside row T) F x

@[expose] def readPanels (P : FoldLayout j e f l) (word : R → I)
    (row : R → Cuts.State (deg j)) (F : X → I → Word n) (T : Finset R)
    (z : Panels T j e f l) (U : Finset R) :=
  univ.filter fun y => ∀ i : T, i.val ∈ U → disclose P word row F T y i = z i

theorem readPanels_eq (P : FoldLayout j e f l) (word : R → I) (row : R → Cuts.State (deg j))
    (F : X → I → Word n) (T : Finset R) (U : Finset R) (sub : U ⊆ T) (x : X) :
    let z := unfoldRows P word row F
    let hist := history (fun i y b => (z y ⟨i,.inr b⟩).1) (fun i y b => (z y ⟨i,.inr b⟩).2) U
    readPanels P word row F T (disclose P word row F T x) U =
      univ.filter fun y => hist y = hist x := by
  dsimp only
  unfold readPanels
  refine filter_congr fun y _ => ?_
  rw [history_eq_iff]
  constructor
  · intro h i hi
    have he := h ⟨i,sub hi⟩ hi
    exact ⟨funext fun b => congrArg Prod.fst (congrFun he b),
      funext fun b => congrArg Prod.snd (congrFun he b)⟩
  intro h i hi
  exact funext fun b => Prod.ext (congrFun (h i.val hi).1 b) (congrFun (h i.val hi).2 b)

end PolylogExtractors.Mosaic.Joint

end

/-! ## Exponential savings on every batch with one failing side -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {a n T m h s q t : ℕ} {A π : ℝ}

theorem discount (hA : 0 ≤ A) (hp : 0 ≤ π) (cost : A*π ≤ 1/2^t)
    (ha : A ≤ 2^a) (r : 3*m ≤ q)
    (room : 2+h+2*q+a*(3*m)+40*h ≤ t*(q-3*m)) :
    A^q * batchPenalty π h q m ≤ 1/(2:ℝ)^(40*h) := by
  have eq : A^q * batchPenalty π h q m =
      (2:ℝ)^(2+h+2*q)*A^(3*m)*(A*π)^(q-3*m) := by
    unfold batchPenalty
    rw [pow_add,pow_mul,mul_pow,pow_add,show (2:ℝ)^2 = 4 by norm_num]
    rw [show A^q = A^(3*m) * A^(q-3*m) by rw [← pow_add,Nat.add_sub_of_le r]]
    ring
  rw [eq]
  refine le_trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA ha _) (by positivity))
    (pow_le_pow_left₀ (mul_nonneg hA hp) cost _) (by positivity) (by positivity)) ?_
  rw [div_pow,one_pow,← pow_mul,← pow_mul,← pow_add,← mul_div_assoc,mul_one,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  exact pow_le_pow_right₀ one_le_two room

theorem Margins.saving (g : Margins n a s T h) (hm : m = smallKeep a h) :
    2+h+2*batch m+a*(3*m)+40*h ≤ lostBits a*(batch m-3*m) := by
  have hs := g.index.scale
  have hh := g.positive
  have h1 : 1024*h ≤ a*m := by
    refine (Nat.mul_le_mul_left 1024
      (pivot_counts (by have := g.index.width; omega : 1 ≤ a) g.base).1).trans_eq ?_
    rw [hm,smallKeep,mul_left_comm]
  have h2 : 8*batch m ≤ a*m := by
    have hsn : 1 ≤ scale n := by unfold scale; omega
    rw [batch,← mul_assoc]
    exact Nat.mul_le_mul_right _ ((by unfold batchScale ratio slackDen; decide :
      8*ratio ≤ batchScale).trans ((Nat.le_mul_of_pos_right _ hsn).trans g.width))
  have h3 : 64*(a*m) ≤ lostBits a*(batch m-3*m) := by
    rw [batch,← Nat.sub_mul,← mul_assoc,← mul_assoc]
    apply Nat.mul_le_mul_right
    refine (Nat.mul_le_mul_left 64 (lost_size (by omega : slackDen ≤ a))).trans ?_
    rw [← mul_assoc,mul_comm]
    exact Nat.mul_le_mul_left _ (by unfold ratio slackDen; decide)
  rw [mul_left_comm a]
  omega

end PolylogExtractors.Mosaic.Joint

end

/-! ## Probability calculations for the independent laws -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Boxes

variable {X Y : Type} [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ}
  {E F G : X → Y → Prop} {u v w : ℝ}

theorem chance_swap (p : X → ℝ) (q : Y → ℝ) (E : X → Y → Prop) :
    chance p q E = chance q p (fun y x => E x y) := by
  simp only [chance,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun y _ => sum_congr rfl fun x _ => mul_left_comm _ _ _)

theorem chance_three (hp : Source p 0) (hq : Source q 0) {D : X → Y → Prop}
    (he : chance p q E ≤ u) (hf : chance p q F ≤ v) (hg : chance p q G ≤ w)
    (cover : ∀ x y, D x y → ¬ E x y → ¬ F x y → G x y) :
    chance p q D ≤ u+(v+w) := by
  refine le_trans (chance_mono hp hq ?_) ((chance_add hp hq E (fun x y => F x y ∨ G x y)).trans
    (add_le_add he ((chance_add hp hq F G).trans (add_le_add hf hg))))
  intro x y hd
  by_cases e : E x y
  · exact Or.inl e
  by_cases f : F x y
  · exact Or.inr (Or.inl f)
  exact Or.inr (Or.inr (cover x y hd e f))

@[expose] def hold (p : X → ℝ) (S : Finset X) := freeze p (fun x => x ∈ S) True

theorem hold_source (hp : Source p 0) (S : Finset X) : Source (hold p S) 0 :=
  freeze_source hp _ _

theorem hold_point (hp : Source p 0) (S : Finset X) (x : X) :
    (if x ∈ S then p x else 0) = wt p S * hold p S x := by
  have eq : fiberAt (fun x => x ∈ S) True = S := by ext y; simp [fiberAt]
  rw [hold,freeze,eq]
  split
  · next hx =>
      split
      · next h => rw [Boxes.cond,ite_eq_left hx,mul_div_cancel₀ _ h.ne']
      next h =>
        have z := le_antisymm (le_of_not_gt h) (nn hp.1 S)
        have zx := le_antisymm ((single_le_sum (f := p) (fun i _ => hp.1 i) hx).trans_eq z) (hp.1 x)
        rw [z,zx,zero_mul]
  next hx =>
    split
    · rw [Boxes.cond,ite_eq_right hx,mul_zero]
    next h => rw [le_antisymm (le_of_not_gt h) (nn hp.1 S),zero_mul]

end PolylogExtractors.Mosaic.Joint

end
