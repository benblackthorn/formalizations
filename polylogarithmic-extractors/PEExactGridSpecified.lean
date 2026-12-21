module

public import PEMultiPickSelection

public section
noncomputable section

open PolylogExtractors.Mosaic.Joint (fiberAt)

/-! # Summing the simultaneous test on a common valid event -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {A X Y I : Type} [Fintype I] [Fintype X] [Fintype Y] [Fintype A] [Zero A]
  {p : X → ℝ} {q : Y → ℝ} {valid : X → Y → Prop} {k Q a r B : ℕ}
  {F : X → I → A} {L : Y → I → A} {rows : A → A → Finset (Cuts.State a)}

@[expose] def sumCost (I : Type) [Fintype I] (a r B Q k : ℕ) :=
  (a+1)*r*Fintype.card I + ((2*a+1)*Q + (seriesCost I (a+1) B Q + k))

theorem small_card (hi : Fintype.card I ≤ 2^a) (Q : ℕ) :
    (small (I × Cuts.State a) Q).card ≤ 2^((2*a+1)*Q) := by
  rw [pow_mul]
  refine (sparse_count Q).trans (Nat.pow_le_pow_left ?_ _)
  rw [Fintype.card_prod,Fintype.card_fin,pow_succ,mul_two]
  have le := Nat.mul_le_mul_right (2^a) hi
  rw [← pow_add,← two_mul] at le
  have := Nat.one_le_pow (2*a) 2 (by decide)
  omega

theorem selection_price (hp : Source p 0) (hq : Source q 0) (w : I → Word (r*a))
    (hi : Fintype.card I ≤ 2^a)
    (no : ∀ x y, valid x y →
      ¬ overflow B Q p q F L x y Prod.fst (board (atWords rows F L x y)))
    (pool : ∀ U : Finset (I × Cuts.State a), U.card ≤ Fintype.card I*r + Q →
      pricedOn valid k (fun x y => if U ⊆ board (atWords rows F L x y) then 1 else 0)) :
    pricedOn valid (sumCost I a r B Q k) (fun x y =>
      if answers w (atWords rows F L x y) then 1 else 0) := by
  let term (S : I → Finset (Cuts.State a)) (U : Finset (I × Cuts.State a)) (x : X) (y : Y) :=
    weight B Q w p q F L rows S U x y *
      (if board S ∪ U ⊆ board (atWords rows F L x y) then 1 else 0)
  refine (pricedOn.sum (lists I a r) (fun S x y => ∑ U ∈ small (I × Cuts.State a) Q,
      term S U x y) lists_card ?_).agree ?_
  · intro S hs
    refine pricedOn.sum _ (term S) (small_card hi Q) ?_
    intro U hu
    have le := (card_union_le (board S) U).trans
      (Nat.add_le_add (board_size (lists_mem.mp hs)) (mem_filter.mp hu).2)
    exact (pricedOn.of_price (weight_price hp hq w S U hi)).mul (pool _ le)
  exact fun x y h => selection_exact hp hq w (no x y h)

end PolylogExtractors.Mosaic.Joint

end

/-! ## One second-moment estimate for both sorts of paths -/

section

open Classical Finset
open scoped symmDiff

namespace PolylogExtractors.Mosaic
open Amplify

variable {I X Y : Type} [LinearOrder I] [Fintype I] [Fintype X] [Fintype Y]
  {s a b : ℕ} {μ γ τ : ℝ} {p : X → ℝ} {q : Y → ℝ}

omit [Fintype X] in
private theorem score_floor {test : X → Finset I → I → Prop} {z : I → X → ℝ} {x : X}
    (hs : 1 ≤ s) (hμ : 0 < μ) (h1 : μ < 1) (hmean : μ * Fintype.card I ≤ s)
    (ok : history_regular test a (10*s) x) (hcost : (10*s:ℝ) * a * μ ≤ 1/4)
    (hz : ∀ i, μ/(1-μ) ≤ z i x) : 1/2 ≤ score (traceOK test) z (10*s) μ x := by
  let c (_ : I) (_ : X) := μ/(1-μ)
  have lo : 1/2 ≤ score (traceOK test) c (10*s) μ x :=
    score_lower_no_hits hs hμ h1 hmean
      (fun T hT => Nat.cast_le.mpr (ok T hT.le)) hcost (fun _ => rfl)
  refine lo.trans <| mul_le_mul_of_nonneg_left (sum_le_sum fun U _ => ?_)
    (pow_nonneg (sub_nonneg.mpr h1.le) _)
  unfold term
  split
  · exact prod_le_prod₀ (fun _ _ => div_nonneg hμ.le (sub_nonneg.mpr h1.le))
      (fun i _ => hz i)
  exact le_rfl

/-- A short path with no local obstruction has score at least one half
on every regular input. The exceptional probability is charged once. -/
theorem trace_probability (left : X → Finset I → I → Prop) (right : Y → Finset I → I → Prop)
    (E : X → Y → Prop) (z : I → X × Y → ℝ) (hp : Source p 0) (hq : Source q 0)
    (hs : 1 ≤ s) (hμ : 0 < μ) (h1 : μ < 1) (hmean : μ * Fintype.card I ≤ s)
    (hcost : (10*s:ℝ) * ((a+b:ℕ):ℝ) * μ ≤ 1/4)
    (hγ : 0 ≤ γ) (hsize : 6*γ*Fintype.card I ≤ 1)
    (floor : ∀ x y, E x y → ∀ i, μ/(1-μ) ≤ z i (x,y))
    (tail : chance p q (fun x y =>
      ¬ (history_regular left a (10*s) x ∧ history_regular right b (10*s) y)) ≤ τ)
    (pairs : ∀ S T : Finset I, S.card ≤ 10*s → T.card ≤ 10*s →
      |∑ u : X × Y, p u.1 * q u.2 * term (traceOK (bothChecks left right)) z S u *
        term (traceOK (bothChecks left right)) z T u| ≤
        γ ^ (S ∆ T).card * (μ / (1 - μ) + γ) ^ (S ∩ T).card) :
    chance p q E ≤ 8*(1-μ)^Fintype.card I + τ := by
  let law (u : X × Y) := p u.1 * q u.2
  let bad (u : X × Y) := ¬ (history_regular left a (10*s) u.1 ∧ history_regular right b (10*s) u.2)
  have nn (u : X × Y) : 0 ≤ law u := mul_nonneg (hp.1 _) (hq.1 _)
  have moment := masked_second_moment (p := law) (good := traceOK (bothChecks left right))
    (z := z) (t := 10*s) hμ h1 hγ hsize pairs
  have extra : (∑ u, if bad u then law u else 0) ≤ τ := by
    simpa only [Fintype.sum_prod_type, chance, mul_sum, mul_ite, mul_one,
      mul_zero, law, bad] using tail
  have bound := masked_event_bound (E := fun u => E u.1 u.2) nn moment
    (fun u hu h => score_floor hs hμ h1 hmean
      (history_regular.both (not_not.mp h).1 (not_not.mp h).2) hcost (floor u.1 u.2 hu)) extra
  simpa only [Fintype.sum_prod_type, chance, mul_sum, mul_ite, mul_one, mul_zero, law] using bound

end PolylogExtractors.Mosaic

end

/-! ## Simultaneous misses of prescribed cells -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic
open Amplify
local notation "𝔽" => ZMod 2

variable {I X Y : Type} [LinearOrder I] [Fintype I] [Fintype X] [Fintype Y]
    {e f l d s L R : ℕ} {μ γ τ : ℝ} {p : X → ℝ} {q : Y → ℝ}

/-- The bound is uniform in the shape and shifts of every bin. -/
theorem all_miss {mul : Word f → Word f → Word f} {c : Word (e/2) → Word e → Word f}
    (hc : TagCorrelation l mul c) (tag : I ↪ Word (e/2)) (room : Fintype.card I + 1 ≤ 2^(e/2))
    (he : e ≤ 2*f*l) {π : Word f →ₗ[𝔽] Word d} (onto : Function.Surjective π)
    (a : X → I → Site e f l) (b : Y → I → Site e f l)
    (hp : Source p 0) (hq : Source q 0) (bins : I → Finset (Word d))
    (hb : ∀ i, ((bins i).card : ℝ) = μ * 2^d)
    (hs : 1 ≤ s) (hμ : 0 < μ) (hh : μ ≤ 1/2) (hmean : μ * Fintype.card I ≤ s)
    (hcost : (10*s:ℝ) * ((L+R:ℕ):ℝ) * μ ≤ 1/4)
    (hγ : rowError 1 e * 2^d ≤ γ) (hsize : 6*γ*Fintype.card I ≤ 1)
    (tail : chance p q (fun x y =>
      ¬ (history_regular (cellChecks p a) L (10*s) x ∧
         history_regular (cellChecks q b) R (10*s) y)) ≤ τ) :
    chance p q (fun x y =>
      ∀ i, π (taggedProduct mul c (tag i) (a x i + b y i)) ∉ bins i) ≤
      8*(1-μ)^Fintype.card I + τ := by
  let word (i : I) (x : X) (y : Y) := π (taggedProduct mul c (tag i) (a x i + b y i))
  let z (i : I) (u : X × Y) := markCenter μ (bins i) (word i u.1 u.2)
  have δ : 0 ≤ rowError 1 e := by unfold rowError; positivity
  have pos := (mul_nonneg δ (by positivity : 0 ≤ (2:ℝ)^d)).trans hγ
  refine trace_probability (cellChecks p a) (cellChecks q b) _ z hp hq hs hμ
    (hh.trans_lt (by norm_num)) hmean hcost pos hsize ?_ tail ?_
  · exact fun _ _ h i => le_of_eq (markCenter_miss (h i)).symm
  have total : (∑ u : X × Y, p u.1 * q u.2) ≤ 1 := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,hq.2.1,mul_one,hp.2.1,le_refl]
  have tests := cell_parity hc tag room he onto a b hp hq (10*s)
  exact marked_pair_from_parity (fun u => mul_nonneg (hp.1 u.1) (hq.1 u.2)) total
    hμ hh hb δ hγ tests.marked

end PolylogExtractors.Mosaic

end

/-! ## Specified empty rows after conditioning on both bundle transcripts -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic
open Amplify Boxes
local notation "𝔽" => ZMod 2

variable {I J B K X Y U : Type} [Field K] [Algebra 𝔽 K] [Fintype B] [Fintype I] [Fintype J]
  [Fintype X] [Fintype Y] [Fintype U] [LinearOrder U] {d e f l s L R m : ℕ}
  {μ γ τ : ℝ} {p : X → ℝ} {q : Y → ℝ} {M : Mixer I J B K e f l d}

theorem fixed_miss (good : M.Good m) (hit : I → J → Word d → Prop)
    (x : X → Slot I J B → Site e f l) (y : Y → Slot I J B → Site e f l)
    {S : Finset I} (o : U ≃ S × J) (a b : S → B → Site e f l)
    (hp : Source p 0) (hq : Source q 0) (ax : ∀ u, p u ≠ 0 → panels S x u = a)
    (by' : ∀ v, q v ≠ 0 → panels S y v = b)
    (hb : ∀ i j, ((univ.filter (hit i j)).card:ℝ) = μ * 2^d)
    (hs : 1 ≤ s) (hμ : 0 < μ) (hh : μ ≤ 1/2) (hmean : μ * Fintype.card U ≤ s)
    (hcost : (10*s:ℝ) * ((L+R:ℕ):ℝ) * μ ≤ 1/4)
    (hγ : rowError 1 e * 2^d ≤ γ) (hsize : 6*γ*Fintype.card U ≤ 1)
    (tail : chance p q (fun u v =>
      ¬ (history_regular (cellChecks p (cells o x)) L (10*s) u ∧
         history_regular (cellChecks q (cells o y)) R (10*s) v)) ≤ τ) :
    chance p q (fun u v => ∀ i ∈ S, (M.readout hit x y).count u v i = 0) ≤
      8*(1-μ)^Fintype.card U + τ := by
  let bins (k : U) := shifted (hit (o k).1.val (o k).2)
    (M.shift (o k).1.val (o k).2 (a (o k).1) (b (o k).1))
  have bin (k : U) : ((bins k).card:ℝ) = μ * 2^d := by unfold bins; rw [shifted,card_map,hb]
  have room := (Nat.add_le_add_right (Fintype.card_le_of_injective _
    (cellSlot B o).injective) 1).trans good.room
  have onto : Function.Surjective M.window := M.enc.surjective.comp good.onto
  have miss := all_miss good.corr ((cellSlot B o).trans M.tag) room good.width onto
    (cells o x) (cells o y) hp hq bins bin hs hμ hh hmean hcost hγ hsize tail
  refine le_trans ?_ miss
  refine sum_le_sum fun u _ => ?_
  by_cases hu : p u = 0
  · rw [hu,zero_mul,zero_mul]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => ?_) (hp.1 u)
  by_cases hv : q v = 0
  · rw [hv,zero_mul,zero_mul]
  refine mul_le_mul_of_nonneg_left ?_ (hq.1 v)
  split
  · next hitless =>
    split
    · exact le_rfl
    rename_i hm
    exfalso
    apply hm
    intro k hk
    have h := (M.readout_shift hit x y o a b u v (ax u hu) (by' v hv) k).mpr hk
    exact (card_pos.mpr (show (univ.filter ((M.readout hit x y).hit (o k).1.val · u v)).Nonempty
      from ⟨(o k).2,mem_filter.mpr ⟨mem_univ _,h⟩⟩)).ne' (hitless _ (o k).1.property)
  split <;> norm_num

end PolylogExtractors.Mosaic

end

/-! ## Conditioning on a prescribed rectangle -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic
open Boxes

variable {X Y : Type} [Fintype X] [Fintype Y] {k k' r : ℕ} {ε : ℝ}
  {p : X → ℝ} {q : Y → ℝ}

/-- Outside the small-side error, a rectangle restriction costs at most
r bits of entropy on each input. -/
theorem corner (hp : Source p k) (hq : Source q k) (he : 0 ≤ ε)
    (room : r+k' ≤ k) (S : Finset X) (T : Finset Y) (E : X → Y → Prop)
    (hc : Source (cond p S) k' → Source (cond q T) k' →
      chance (cond p S) (cond q T) E ≤ ε) :
    (∑ x ∈ S, p x * ∑ y ∈ T, q y * (if E x y then 1 else 0)) ≤
      ε * (∑ x ∈ S, p x) * (∑ y ∈ T, q y) + 1/(2:ℝ)^r := by
  let test (x : X) (y : Y) : ℝ := if E x y then 1 else 0
  have small : onBox p q (S,T) test ≤ wt p S * wt q T := by
    rw [← side_product]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hp.1 x) (hq.1 y))
    unfold test
    split <;> simp
  have eq : (∑ x ∈ S, p x * ∑ y ∈ T, q y * (if E x y then 1 else 0)) =
      onBox p q (S,T) test := by simp only [onBox,test,mul_sum,← mul_assoc]
  rw [eq]
  change onBox p q (S,T) test ≤ ε * wt p S * wt q T + _
  have pos := mul_nonneg (mul_nonneg he (nn hp.1 S)) (nn hq.1 T)
  by_cases a : 1/(2:ℝ)^r ≤ wt p S
  · by_cases b : 1/(2:ℝ)^r ≤ wt q T
    · have main := hc (Folded.input_source hp a room) (Folded.input_source hq b room)
      have mass : 0 < wt p S * wt q T :=
        mul_pos (lt_of_lt_of_le (by positivity) a) (lt_of_lt_of_le (by positivity) b)
      simp only [chance,mul_sum,← mul_assoc] at main
      rw [restrict_box, div_le_iff₀ mass, ← mul_assoc] at main
      exact main.trans (le_add_of_nonneg_right (by positivity))
    have le := mul_le_of_le_one_left (nn hq.1 T) ((up hp.1 (subset_univ S)).trans_eq hp.2.1)
    exact small.trans (le.trans ((le_of_not_ge b).trans (le_add_of_nonneg_left pos)))
  have le := mul_le_of_le_one_right (nn hp.1 S) ((up hq.1 (subset_univ T)).trans_eq hq.2.1)
  exact small.trans (le.trans ((le_of_not_ge a).trans (le_add_of_nonneg_left pos)))

end PolylogExtractors.Mosaic

end

/-! ## Averaging conditional comparisons over two disclosed labels -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic
open Boxes

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  {k k' r a b : ℕ} {ε : ℝ} {p : X → ℝ} {q : Y → ℝ}

/-- Paying a+b bits for the number of pairs of labels simplifies
the accounting for the small rectangles. -/
theorem split_labels (hp : Source p k) (hq : Source q k) (he : 0 ≤ ε)
    (f : X → A) (g : Y → B) (ha : Fintype.card A ≤ 2^a) (hb : Fintype.card B ≤ 2^b)
    (room : a+b+r+k' ≤ k) (E : X → Y → Prop)
    (hc : ∀ i j, Source (cond p (fiberAt f i)) k' → Source (cond q (fiberAt g j)) k' →
      chance (cond p (fiberAt f i)) (cond q (fiberAt g j)) E ≤ ε) :
    chance p q E ≤ ε + 1/(2:ℝ)^r := by
  have totalP : ∑ i, wt p (fiberAt f i) = 1 := (sum_fiberwise univ f p).trans hp.2.1
  have totalQ : ∑ j, wt q (fiberAt g j) = 1 := (sum_fiberwise univ g q).trans hq.2.1
  have decomp : chance p q E = ∑ i, ∑ j,
      ∑ x ∈ fiberAt f i, p x * ∑ y ∈ fiberAt g j, q y * (if E x y then 1 else 0) := by
    rw [chance, ← sum_fiberwise univ f]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_sum]
    exact congrArg (p x * ·) (sum_fiberwise univ g _).symm
  rw [decomp]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    corner hp hq he room _ _ E (hc i j)).trans ?_
  change (∑ i, ∑ j, (ε * wt p (fiberAt f i) * wt q (fiberAt g j) + 1/(2:ℝ)^(a+b+r))) ≤ _
  simp only [sum_add_distrib, ← mul_sum, totalP, totalQ, mul_one, sum_const, nsmul_eq_mul,
    card_univ]
  refine add_le_add le_rfl ?_
  rw [← mul_assoc, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, pow_add, pow_add]
  exact mul_le_mul_of_nonneg_right (by rw [mul_comm]; exact_mod_cast Nat.mul_le_mul ha hb)
    (by positivity)

end PolylogExtractors.Mosaic

end

/-! ## Choosing eligibility on the normalized light input laws -/

section

namespace PolylogExtractors.Mosaic
open Classical Finset

theorem drop_cap {X : Type} [Fintype X] {μ : X → ℝ} {K : ℕ}
    (h : Source μ K) : Source μ 0 :=
  History.source_zero h.1 h.2.1

variable {I X Y : Type} [Fintype I] [LinearOrder I] [Fintype X] [Fintype Y]

end PolylogExtractors.Mosaic

end

/-! ## Probability bound for any specified set of empty rows -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic
open Amplify Boxes
local notation "𝔽" => ZMod 2

variable {I J B K X Y U : Type} [Field K] [Algebra 𝔽 K] [Fintype B] [Fintype I] [Fintype J]
  [Fintype X] [Fintype Y] [Fintype U] [LinearOrder U] [DecidableEq B]
  {d e f l s L R m k k' r : ℕ} {μ γ τ : ℝ}
  {p : X → ℝ} {q : Y → ℝ} {M : Mixer I J B K e f l d}

private theorem fixed_piece {A : Type} (t : X → A) (a : A) (p : X → ℝ)
    (x : X) (h : cond p (fiberAt t a) x ≠ 0) : t x = a := by
  by_contra ne
  simp [Boxes.cond,fiberAt,ne] at h

/-- This is the estimate on specified empties before absorbing the two
error terms. The extra factor of two in the bit allowance counts pairs
of transcripts, even on rectangles where one side is small. -/
theorem specified (good : M.Good m) (hit : I → J → Word d → Prop)
    (x : X → Slot I J B → Site e f l) (y : Y → Slot I J B → Site e f l)
    {S : Finset I} (o : U ≃ S × J) (hp : Source p k) (hq : Source q k)
    (hb : ∀ i j, ((univ.filter (hit i j)).card:ℝ) = μ * 2^d)
    (hs : 1 ≤ s) (hμ : 0 < μ) (hh : μ ≤ 1/2) (hmean : μ * Fintype.card U ≤ s)
    (hcost : (10*s:ℝ) * ((L+R:ℕ):ℝ) * μ ≤ 1/4)
    (hγ : rowError 1 e * 2^d ≤ γ) (hsize : 6*γ*Fintype.card U ≤ 1)
    (room : 2*(Fintype.card B * siteBits e f l * S.card) + r + k' ≤ k)
    (ht : 0 ≤ τ)
    (tail : ∀ (p' : X → ℝ) (q' : Y → ℝ), Source p' k' → Source q' k' →
      chance p' q' (fun u v =>
        ¬ (history_regular (cellChecks p' (cells o x)) L (10*s) u ∧
           history_regular (cellChecks q' (cells o y)) R (10*s) v)) ≤ τ) :
    chance p q (fun u v => ∀ i ∈ S, (M.readout hit x y).count u v i = 0) ≤
      8*((1-μ)^Fintype.card J)^S.card + τ + 1/(2:ℝ)^r := by
  let _ : Fintype (B → Site e f l) := inferInstance
  let _ : Fintype S := inferInstance
  have msg : Fintype.card (S → B → Site e f l) ≤ 2^(Fintype.card B * siteBits e f l * S.card) := by
    rw [Fintype.card_fun,Fintype.card_coe,panel_card,← pow_mul]
  have size : Fintype.card U = Fintype.card J * S.card := by
    rw [Fintype.card_congr o,Fintype.card_prod,Fintype.card_coe,mul_comm]
  have hy : 0 ≤ 1-μ := sub_nonneg.mpr (hh.trans (by norm_num))
  rw [two_mul] at room
  refine split_labels hp hq (by positivity) (panels S x) (panels S y) msg msg room _ ?_
  intro a b ha hd
  rw [← pow_mul, ← size]
  exact fixed_miss good hit x y o a b (drop_cap ha) (drop_cap hd) (fixed_piece _ _ _)
    (fixed_piece _ _ _) hb hs hμ hh hmean hcost hγ hsize (tail _ _ ha hd)

end PolylogExtractors.Mosaic

end
