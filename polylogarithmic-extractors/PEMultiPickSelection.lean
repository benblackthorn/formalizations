module

public import PEMultiPickCharge
public import PEMultiPickLists

public section
noncomputable section

/-! # The receiver's answers for a fixed list of newly disclosed labels -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {I X Y A : Type} [Fintype X] [Fintype Y] [Zero A]

/-- The receiver recognizes the live positions among the newly revealed labels. -/
@[expose] def reply (good : I → A → Y → Prop) (V : Finset I) (z : I → A) (y : Y) :=
  V.filter fun i => good i (z i) y

/-- The sender's known live set is W. Only positions in S still need to be checked. -/
@[expose] def result (p : X → ℝ) (f : X → I → A) (d : I → ℕ)
    (good : I → A → Y → Prop) (W S : Finset I) (x : X) (y : Y) : ℂ :=
  if light p f d (f x) (W ∪ reply good S (f x) y) then 1 else 0

/-- The sender's labels on the known positions `W` agree with record `r`. -/
@[expose] def known (f : X → I → A) (W : Finset I) (r : I → A) (x : X) : Prop :=
  ∀ i ∈ W, f x i = r i

/-- Lightness indicator for known and newly accepted positions, zero for inconsistent records. -/
@[expose] def state (p : X → ℝ) (f : X → I → A) (d : I → ℕ)
    (good : I → A → Y → Prop) (W S : Finset I) (r : I → A) (x : X) (y : Y) : ℂ :=
  if known f W r x then result p f d good W S x y else 0

variable {p : X → ℝ} {f : X → I → A} {d : I → ℕ}
  {good : I → A → Y → Prop} {W S V : Finset I} {a : ℕ} {r z : I → A}

omit [Fintype Y] in
theorem reply_union (good : I → A → Y → Prop) (y : Y) {x : I → A} (hv : V ⊆ S)
    (he : excerpt x V = z) :
    reply good S x y = reply good V z y ∪ reply good (S \ V) x y := by
  ext i
  by_cases hi : i ∈ V
  · have h : x i = z i := by simpa only [excerpt,ite_eq_left hi] using congrFun he i
    simp [reply,hi,hv hi,h]
  simp [reply,hi]

theorem answer_price (hv : V ⊆ S)
    (ih : ∀ (W : Finset I) (r : I → A), Price (reserve a d (S \ V))
      (state p f d good W (S \ V) r)) :
    Price (V.card + reserve a d (S \ V)) (fun x y =>
      if known f W r x ∧ excerpt (f x) V = z then result p f d good W S x y else 0) := by
  let r' : I → A := fun i => if i ∈ V then z i else r i
  let P (x : X) := known f W r x ∧ excerpt (f x) V = z
  let F (U : Finset I) (x : X) (y : Y) :=
    ((if P x then (1:ℂ) else 0) * (if reply good V z y = U then 1 else 0)) *
      state p f d good (W ∪ U) (S \ V) r' x y
  have hF : ∀ U ∈ V.powerset, Price (reserve a d (S \ V)) (F U) := by
    intro U _
    simpa only [F,zero_add] using
      (Price.sep (fun x => if P x then (1:ℂ) else 0)
        (fun y => if reply good V z y = U then (1:ℂ) else 0)).mul (ih (W ∪ U) r')
  have eq : (fun x y => if P x then result p f d good W S x y else 0) =
      (fun x y => ∑ U ∈ V.powerset, F U x y) := by
    funext x y
    rw [sum_eq_single_of_mem (reply good V z y) (mem_powerset.mpr (filter_subset ..))]
    · by_cases h : P x
      · have hr : known f (W ∪ reply good V z y) r' x := by
          intro i hi
          by_cases hV : i ∈ V
          · simpa only [r',excerpt,ite_eq_left hV] using congrFun h.2 i
          have hw : i ∈ W := (mem_union.mp hi).resolve_right
            (fun h => hV (filter_subset _ _ h))
          simpa only [r',ite_eq_right hV] using h.1 i hw
        simp only [F, h, ite_true, one_mul, state, hr, result, reply_union good y hv h.2,
          union_assoc]
      simp only [F,ite_eq_right h,zero_mul]
    intro U _ hu
    simp [F,Ne.symm hu]
  rw [show (fun x y => if known f W r x ∧ excerpt (f x) V = z
      then result p f d good W S x y else 0) = _ from eq]
  exact Price.sum _ _ (le_of_eq (card_powerset V)) hF

end PolylogExtractors.Mosaic.Joint

end

/-! ## Sending the chosen tuple from its public list -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {I X Y A : Type} [Fintype I] [Fintype X] [Fintype Y] [Fintype A] [Zero A]
  {p : X → ℝ} {a : ℕ} {f : X → I → A} {d : I → ℕ}
  {good : I → A → Y → Prop} {W S V : Finset I} {r : I → A}

/-- The known labels agree with `r` and the gain on `V` exceeds `2^(-(a * |V|))`. -/
@[expose] def sending (p : X → ℝ) (f : X → I → A) (d : I → ℕ)
    (r : I → A) (W : Finset I) (a : ℕ) (V : Finset I) (x : X) :=
  known f W r x ∧ excerpt (f x) V ∈ options p f d r W V a

theorem message_price (hp : Source p 0) (hw : light p f d r W)
    (ha : Fintype.card I + 1 ≤ 2^a) (hv : V ⊆ S)
    (ih : ∀ (W : Finset I) (r : I → A), Price (reserve a d (S \ V))
      (state p f d good W (S \ V) r)) :
    Price (packet a d S V) (fun x y =>
      if sending p f d r W a V x then result p f d good W S x y else 0) := by
  let Q (z : I → A) (x : X) := known f W r x ∧ excerpt (f x) V = z
  have haveQ (z : I → A) :
      Price (V.card + reserve a d (S \ V))
        (fun x y => @ite ℂ (Q z x) (Classical.propDecidable _) (result p f d good W S x y) 0) := by
    convert answer_price (p := p) (good := good) (W := W) (r := r) (z := z) hv ih using 1
    funext x y
    by_cases h : known f W r x ∧ excerpt (f x) V = z <;> simp only [Q,h,↓reduceIte]
  have cover (x : X) (h : sending p f d r W a V x) :
      ∃ z ∈ options p f d r W V a, Q z x :=
    ⟨excerpt (f x) V,h.2,h.1,rfl⟩
  unfold packet
  exact paste_left_fixed (options p f d r W V a)
    (result p f d good W S) (sending p f d r W a V) Q
    (options_size hp hw ha V) cover (fun z _ => haveQ z)

end PolylogExtractors.Mosaic.Joint

end

/-! ## Rank bound for testing that no live subset is heavy -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {I X Y A : Type} [Fintype I] [Fintype X] [Fintype Y] [Fintype A] [Zero A]
  {p : X → ℝ} {a : ℕ}

/-- Charge for each announced tuple and each vector of replies once.
Every recursive call has fewer unknown positions. -/
theorem state_price (hp : Source p 0) (f : X → I → A) (d : I → ℕ)
    (good : I → A → Y → Prop) (ha : 2 * Fintype.card I ≤ 2^a)
    (ha' : Fintype.card I + 1 ≤ 2^a) (S W : Finset I) (r : I → A) :
    Price (reserve a d S) (state p f d good W S r) := by
  induction S using Finset.strongInductionOn generalizing W r with
  | _ S ih =>
    by_cases hw : light p f d r W
    · rcases S.eq_empty_or_nonempty with rfl|hn
      · have eq : state p f d good W ∅ r =
            fun x _ => if known f W r x then 1 else 0 := by
          funext x y
          by_cases hx : known f W r x
          · have hl := hw.congr (y := f x) (fun i hi => (hx i hi).symm)
            simp [state,hx,result,reply,hl]
          simp [state,hx]
        rw [eq]
        refine Price.mono (L := 0) ?_ (Nat.zero_le _)
        simpa only [mul_one] using
          Price.sep (fun x => if known f W r x then 1 else 0) (fun _ : Y => (1:ℂ))
      refine by_packet d ((Nat.mul_le_mul_left _ (card_le_univ S)).trans ha) hn
        (known f W r) (fun x => light p f d (f x) (W ∪ S))
        (sending p f d r W a)
        (result p f d good W S) ?_ ?_ ?_
      · intro x _ hl y
        have hsub : W ∪ reply good S (f x) y ⊆ W ∪ S :=
          union_subset_union Subset.rfl (filter_subset ..)
        unfold result
        rw [ite_eq_left (hl.mono hsub)]
      · intro x hx hl
        obtain ⟨V,hV,he⟩ := reveal_set hp hw hx hl ha
        exact ⟨V,hV,hx,he⟩
      intro V hV
      obtain ⟨hne,hsub⟩ := mem_erase.mp hV
      have hv := mem_powerset.mp hsub
      have hlt := sdiff_ssubset hv (ne_empty_iff_nonempty.mp hne)
      exact message_price hp hw ha' hv (ih _ hlt)
    have eq : state p f d good W S r = fun _ _ => 0 := by
      funext x y
      by_cases hx : known f W r x
      · have hn : ¬ light p f d (f x) (W ∪ reply good S (f x) y) :=
          fun h => hw ((h.mono subset_union_left).congr hx)
        simp only [state,ite_eq_left hx,result,ite_eq_right hn]
      simp only [state,ite_eq_right hx]
    rw [eq]
    exact (Price.const (0:ℂ)).mono (Nat.zero_le _)

/-- The sender reveals its own labels only at positions selected by a heavy set.
The receiver may use the revealed label and its entire input to test liveness. -/
theorem light_price (hp : Source p 0) (f : X → I → A) (d : I → ℕ)
    (good : I → A → Y → Prop) (ha : 2 * Fintype.card I ≤ 2^a)
    (ha' : Fintype.card I + 1 ≤ 2^a) (S : Finset I) :
    Price (reserve a d S) (fun x y =>
      if light p f d (f x) (S.filter fun i => good i (f x i) y) then 1 else 0) := by
  convert state_price hp f d good ha ha' S ∅ 0 using 1
  funext x y
  simp [state,known,result,reply]

end PolylogExtractors.Mosaic.Joint

end

/-! ## Rank bound for testing lightness on both sides -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {I J A X Y : Type} [Fintype I] [Fintype A] [Zero A]
  [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ} {a B Q : ℕ}

/-- Logarithmic rank allowance for one side's lightness test at total degree `Q`. -/
@[expose] def budget (I : Type) [Fintype I] (a B Q : ℕ) :=
  B*Q + (3*a+2)*Fintype.card I

theorem reserve_le {z : I → ℕ} (hz : bitSum z univ ≤ Q) :
    reserve a (bits B z) univ ≤ budget I a B Q := by
  unfold reserve budget bits bitSum
  rw [card_univ,← mul_sum]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hz) _

theorem eligible_price (hp : Source p 0) (hq : Source q 0)
    (f : X → I → A) (g : Y → I → A) (owner : J → I) (L : X → Y → Finset J)
    (live : I → A → A → Prop)
    (hl : ∀ x y i, i ∈ (L x y).image owner ↔ live i (f x i) (g y i))
    (ha : 2 * Fintype.card I ≤ 2^a) (ha' : Fintype.card I + 1 ≤ 2^a)
    {z : I → ℕ} (hz : bitSum z univ ≤ Q) :
    Price (budget I a B Q + budget I a B Q) (fun x y =>
      if jointLight B p q f g x y ((L x y).image owner) z then 1 else 0) := by
  have eq (x : X) (y : Y) :
      (univ.filter fun i => live i (f x i) (g y i)) = (L x y).image owner := by
    ext i
    simp only [mem_filter,mem_univ,true_and,hl]
  have h₁ := (light_price hp f (bits B z) (fun i b y => live i b (g y i)) ha ha' univ).mono
    (reserve_le hz)
  have h₂ := (light_price hq g (bits B z) (fun i b x => live i (f x i) b) ha ha' univ).mono
    (reserve_le hz)
  have ht := h₁.mul (swap_price h₂)
  simp only [eq] at ht
  convert ht using 1
  funext x y
  unfold jointLight
  by_cases h : light p f (bits B z) (f x) ((L x y).image owner) <;> simp [h]

end PolylogExtractors.Mosaic.Joint

end

/-! ## Rank of the coefficients of the simultaneous polynomial -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {I J A X Y : Type} [Fintype I] [Fintype A] [Zero A]
  [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ} {a B Q R : ℕ}

/-- Cost of summing mixed differences over count vectors and testing both sides. -/
@[expose] def seriesCost (I : Type) [Fintype I] (a B Q : ℕ) :=
  a*Fintype.card I + (Fintype.card I + (budget I a B Q + budget I a B Q))

theorem series_price (hp : Source p 0) (hq : Source q 0)
    (f : X → I → A) (g : Y → I → A) (owner : J → I) (L : X → Y → Finset J)
    (live : I → A → A → Prop)
    (hl : ∀ x y i, i ∈ (L x y).image owner ↔ live i (f x i) (g y i))
    (ha : 2 * Fintype.card I ≤ 2^a) (ha' : Fintype.card I + 1 ≤ 2^a)
    (hr : R+1 ≤ 2^a) (S : Finset J) :
    Price (seriesCost I a B Q) (fun x y => series R Q B p q f g x y owner (L x y) S) := by
  have count : (lowBox I R Q).card ≤ 2^(a * Fintype.card I) := by
    apply le_trans (card_filter_le ..)
    rw [box_card,pow_mul]
    exact Nat.pow_le_pow_left hr _
  refine Price.sum _ (fun z x y =>
    ∑ U ∈ (positiveSet z).powerset, coeff B p q f g x y owner (L x y) z U S) count ?_
  intro z hz
  have subs : (positiveSet z).powerset.card ≤ 2 ^ Fintype.card I := by
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) (card_le_univ _)
  refine Price.sum _ (fun U x y => coeff B p q f g x y owner (L x y) z U S) subs ?_
  intro U _
  have hu : bitSum (corner z U) univ ≤ Q :=
    (sum_le_sum (fun i _ => corner_le z U i)).trans (mem_filter.mp hz).2
  let c := (-1:ℂ)^U.card * ((-1:ℂ)^S.card * (if counts owner S ≤ corner z U then 1 else 0))
  have ht := (Price.const c).mul (eligible_price (B := B) hp hq f g owner L live hl ha ha' hu)
  rw [zero_add] at ht
  convert ht using 1
  funext x y
  by_cases h : counts owner S ≤ corner z U <;> simp [coeff,c,h]

end PolylogExtractors.Mosaic.Joint

end

/-! ## The polynomial for all the prescribed answers -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {I A X Y : Type} [Fintype I] [Fintype X] [Fintype Y]
  {p : X → ℝ} {q : Y → ℝ} {a r B Q : ℕ} {x : X} {y : Y}

/-- Empties in a single word are determined by its two labels. -/
@[expose] def atWords (rows : A → A → Finset (Cuts.State a)) (f : X → I → A) (g : Y → I → A)
    (x : X) (y : Y) (i : I) := rows (f x i) (g y i)

/-- Series coefficient for `U`, zero unless the lists give the requested answers and forbid every
position in `U`. -/
@[expose] def weight (B Q : ℕ) (w : I → Word (r*a)) (p : X → ℝ) (q : Y → ℝ)
    (f : X → I → A) (g : Y → I → A) (rows : A → A → Finset (Cuts.State a))
    (S : I → Finset (Cuts.State a)) (U : Finset (I × Cuts.State a)) (x : X) (y : Y) : ℂ :=
  if answers w S ∧ U ⊆ forbidden r S then
    series (2^a) Q B p q f g x y Prod.fst
      (board (atWords rows f g x y) ∩ forbidden r S) U
  else 0

variable {f : X → I → A} {g : Y → I → A} {rows : A → A → Finset (Cuts.State a)}

theorem weight_price [Fintype A] [Zero A] (hp : Source p 0) (hq : Source q 0)
    (w : I → Word (r*a)) (S : I → Finset (Cuts.State a)) (U : Finset (I × Cuts.State a))
    (hi : Fintype.card I ≤ 2^a) :
    Price (seriesCost I (a+1) B Q) (weight B Q w p q f g rows S U) := by
  unfold weight
  by_cases test : answers w S ∧ U ⊆ forbidden r S
  · simp only [ite_eq_left test]
    have ha : 1 ≤ 2^a := Nat.one_le_pow _ _ (by decide)
    apply series_price hp hq f g _ _ (fun i b c => ∃ j ∈ rows b c, banned r (S i) j)
    · intro x y i
      simp only [mem_image,mem_inter,board_mem,forbidden,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨⟨i',j⟩,⟨he,hb⟩,eq⟩
        change i' = i at eq
        subst i'
        exact ⟨j,he,hb⟩
      exact fun ⟨j,he,hb⟩ => ⟨(i,j),⟨he,hb⟩,rfl⟩
    all_goals rw [pow_succ]; omega
  simp only [ite_eq_right test]
  exact (Price.const 0).mono (Nat.zero_le _)

variable [Zero A]

theorem weight_correct (hp : Source p 0) (hq : Source q 0) (w : I → Word (r*a))
    (safe : ¬ overflow B Q p q f g x y Prod.fst (board (atWords rows f g x y)))
    (S : I → Finset (Cuts.State a)) :
    (∑ U ∈ small (I × Cuts.State a) Q, weight B Q w p q f g rows S U x y *
      (if board S ∪ U ⊆ board (atWords rows f g x y) then 1 else 0)) =
      if answers w S ∧ board S ⊆ board (atWords rows f g x y) ∧
        board (atWords rows f g x y) ∩ forbidden r S = ∅ then 1 else 0 := by
  let E := board (atWords rows f g x y)
  let L := E ∩ forbidden r S
  have hl : L ⊆ E := inter_subset_left
  have hc : ∀ i, counts Prod.fst L i ≤ 2^a := by
    intro i
    apply (counts_mono Prod.fst hl i).trans
    rw [show E = board (atWords rows f g x y) from rfl,board_counts]
    exact (card_le_univ _).trans_eq (by simp [Cuts.State])
  have ho : ¬ overflow B Q p q f g x y Prod.fst L := by
    rintro ⟨T,ht,hc,hw⟩
    exact safe ⟨T,ht.trans hl,hc,hw⟩
  by_cases hs : answers w S
  · by_cases he : board S ⊆ E
    · have eq : (if answers w S ∧ board S ⊆ E ∧ L = ∅ then (1:ℂ) else 0) =
          (if L = ∅ then 1 else 0) := by simp only [hs,he,true_and]
      refine Eq.trans ?_ ((series_exact hp hq hc ho).trans
        (by rw [eq]; split <;> simp_all only [↓reduceIte]))
      refine sum_congr rfl fun U _ => ?_
      by_cases hu : U ⊆ forbidden r S
      · simp only [weight,hs,true_and,hu,ite_true,union_subset_iff,show board S ⊆
          board (atWords rows f g x y) from he,L,E,subset_inter_iff,and_true]
      simp only [weight,hs,zero_mul,L,subset_inter_iff,hu,
        and_false,ite_false,mul_zero]
    change ¬ board S ⊆ board (atWords rows f g x y) at he
    simp [he,union_subset_iff]
  simp [weight,hs]

/-- A single exceptional event suffices for all disjoint list cases. -/
theorem selection_exact (hp : Source p 0) (hq : Source q 0) (w : I → Word (r*a))
    (safe : ¬ overflow B Q p q f g x y Prod.fst (board (atWords rows f g x y))) :
    (∑ S ∈ lists I a r,
      ∑ U ∈ small (I × Cuts.State a) Q, weight B Q w p q f g rows S U x y *
        (if board S ∪ U ⊆ board (atWords rows f g x y) then 1 else 0)) =
      if answers w (atWords rows f g x y) then 1 else 0 := by
  rw [answers_sum]
  exact sum_congr rfl fun S _ => weight_correct hp hq w safe S

end PolylogExtractors.Mosaic.Joint

end
