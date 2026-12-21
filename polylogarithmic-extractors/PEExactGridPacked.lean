module

public import PEMultiPickCostLimit

public section
noncomputable section

/-! # From the checked probability budget to a complex profile -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

open Compression

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  {n H k : ℕ} {p : X → ℝ} {q : Y → ℝ}

theorem indicator_fit (f : X → Y → Prop) [∀ x y, Decidable (f x y)] (A : X → Y → ℂ)
    (cost : Price k A)
    (err : chance p q (fun x y => A x y ≠ if f x y then 1 else 0) ≤ 1/(2:ℝ)^H) :
    ∃ B : Matrix X Y ℂ, B.rank ≤ 2^k ∧
      (∑ x, p x * ∑ y, q y * (if B x y = (ind (f x y) : ℂ) then 0 else (1:ℝ))) ≤ 1/(2:ℝ)^H := by
  refine ⟨Matrix.of A,cost,le_trans (le_of_eq ?_) err⟩
  unfold chance
  refine sum_congr rfl fun x _ => congrArg (p x * ·) (sum_congr rfl fun y _ => ?_)
  by_cases h : f x y <;> simp [ind,h]

theorem full_price [DecidableEq I] (u : X → I → Word n) (v : (I → Word n) → Y → ℂ)
    (h : Fintype.card I*n ≤ k) : Price k (fun x y => v (u x) y) := by
  refine message_left u v ?_
  rw [Fintype.card_fun,show Fintype.card (Word n) = 2^n by simp [Word,ZMod.card],
    ← pow_mul,mul_comm]
  exact Nat.pow_le_pow_right (by decide) h

theorem exact_indicators {v : ℕ} [DecidableEq I]
    (σ : Word n → Word v)
    (F : X → I → Word n) (L : Y → I → Word n) (w : I → Word v)
    (cost : Fintype.card I*n ≤ k) :
    Lift.Fits (fun x y => ind (∀ i, σ ((F x + L y) i) = w i)) H k := by
  intro p q _ _
  let W (z : I → Word n) (y : Y) : ℂ := ind (∀ i, σ ((z + L y) i) = w i)
  exact ⟨Matrix.of (fun x y => W (F x) y),full_price F W cost,by simp [W]⟩

end PolylogExtractors.Mosaic.Joint

end

/-! ## A uniform profile including all higher precisions -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K] [LinearOrder I] [Fintype I]
  [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l n s h m : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {word : R → I} {row : R → Cuts.State (deg j)}
  {F : X → I → Word n} {L : Y → I → Word n} {S : Finset R}

open Compression

@[expose] def slope (C b a : ℕ) := finalRate C b*(a*a)

theorem RateCard.charged {a b C H : ℕ} (card : RateCard b a e f l) (hh : a ≤ H) :
    recombineCost C a e f l H ≤ slope C b a * H :=
  (card.final hh).trans_eq (by rw [slope,mul_assoc,mul_comm (a*a)])

theorem RateCard.one {a b C : ℕ} (ha : 1 ≤ a) : 1 ≤ slope C b a :=
  Nat.mul_pos (show 0 < finalRate C b by unfold finalRate; omega) (Nat.mul_pos ha ha)

theorem Regime.packed_profile [Fintype K] {C v b : ℕ} (r : Regime P M n s)
    (cost : PoolCost C) (width : batchScale * scale n ≤ deg j)
    (card : RateCard b (deg j) e f l) (F : X → I → Word n) (L : Y → I → Word n)
    (hv : v ≤ s) (w : I → Word (v*deg j)) (ht : 1 ≤ Fintype.card I) (hn : Fintype.card I ≤ n) :
    Lift.Profile (fun x y => ind (∀ i, packed P M s v ((F x + L y) i) = w i))
      (Fintype.card I*s) (slope C b (deg j)) := by
  refine ⟨fun x y => ?_,?_⟩
  · rw [abs_of_nonneg (Compression.unit _).1]
    exact (Compression.unit _).2
  intro H hh
  by_cases h : H < Fintype.card I*n
  · intro p q hp hq
    have ha := (r.low.trans (Nat.le_mul_of_pos_left s ht)).trans hh
    obtain ⟨A,ca,ea⟩ := r.recombine cost width hp hq F L hv w ht hn hh h
    exact indicator_fit (fun x y => ∀ i, packed P M s v ((F x + L y) i) = w i)
      A (ca.mono (card.charged ha)) ea
  exact exact_indicators (packed P M s v) F L w
    ((le_of_not_gt h).trans (Nat.le_mul_of_pos_left H (RateCard.one card.pos)))

end PolylogExtractors.Mosaic.Joint

end

/-! ## Probability that every retained row has a hit -/

section

open Classical Finset
open scoped symmDiff

namespace PolylogExtractors.Mosaic
open Amplify
local notation "𝔽" => ZMod 2

variable {I J B K X Y : Type} [LinearOrder I] [Fintype I] [Fintype J] [Fintype B]
  [DecidableEq J] [Field K] [Algebra 𝔽 K] [Fintype K] {d e f l a t s L R : ℕ}
  {π γ τ : ℝ} {hit : I → J → Word d → Prop} {M : Mixer I J B K e f l d}
  [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ}

theorem hit_all (good : M.Good (2*t)) (spec : RowLaw hit a t (Fintype.card B) e π γ)
    (hp : Source p 0) (hq : Source q 0) (x : X → Slot I J B → Site e f l)
    (y : Y → Slot I J B → Site e f l)
    (hs : 1 ≤ s) (hmean : π * Fintype.card I ≤ s)
    (hcost : (10*s:ℝ) * ((L+R:ℕ):ℝ) * π ≤ 1/4) (hsize : 6*(2*γ)*Fintype.card I ≤ 1)
    (tail : chance p q (fun u v =>
      ¬ (history_regular (rowChecks p x) L (10*s) u ∧
         history_regular (rowChecks q y) R (10*s) v)) ≤ τ) :
    chance p q (fun u v => ∀ i, 0 < rowCount (hit i) (M.eval (x u + y v) i)) ≤
      8*(1-π)^Fintype.card I + τ := by
  let F (i : I) := scoreRow (hit i) t π
  let w (u : X) (v : Y) := M.eval (x u + y v)
  let z (i : I) (u : X × Y) := F i (w u.1 u.2 i)
  have hπ : π < 1 := spec.small.trans_lt (by norm_num)
  refine trace_probability (rowChecks p x) (rowChecks q y) _ z hp hq hs spec.positive hπ
    hmean hcost (mul_nonneg zero_le_two spec.gamma) hsize ?_ tail ?_
  · exact fun _ _ h i => ideal_lower spec.odd hπ.le (h i)
  intro S T _ _
  refine le_trans (le_of_eq (congrArg abs (joined_box (S := S) (T := T) p q
    (rowChecks p x) (rowChecks q y) F w))) ?_
  refine le_trans (compare_paths good spec hp hq x y S T (joined F (S ∩ T)) ?_)
    (joined_cost F spec.gamma (fun i => (spec.score i).1) (fun i => (spec.score i).2))
  intro i
  unfold joined
  split
  · exact Or.inr (Or.inl rfl)
  exact Or.inl rfl

end PolylogExtractors.Mosaic

end

/-! ## Taking a prescribed subfamily of rows -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic
open Tower Amplify Boxes

local notation "𝔽" => ZMod 2

variable {I A J B K : Type} {n e f l d j m s k : ℕ}

@[expose] def rowEmbedding (v : I ↪ A) : Slot I J B ↪ Slot A J B where
  toFun i := ⟨v i.1,i.2⟩
  inj' := by
    rintro ⟨i,x⟩ ⟨i',x'⟩ eq
    have hi : i = i' := v.injective (congrArg Sigma.fst eq)
    subst i'
    exact eq_of_heq (by cases eq; rfl)

variable [Field K] [Algebra 𝔽 K]

@[expose] def Mixer.subrows (M : Mixer A J B K e f l d) (v : I ↪ A) :
    Mixer I J B K e f l d :=
  ⟨M.mul,M.coeff,(rowEmbedding v).trans M.tag,M.A,M.enc,M.π⟩

theorem Mixer.Good.subrows [Fintype I] [Fintype A] [Fintype J] [Fintype B]
    {M : Mixer A J B K e f l d} (g : M.Good m) (v : I ↪ A) :
    (M.subrows v).Good m :=
  ⟨g.corr,g.onto,g.spreads,g.size,g.nonempty,
    (Nat.add_le_add_right (Fintype.card_le_of_injective _
      (rowEmbedding v).injective) 1).trans g.room,g.width⟩

variable [Fintype I] {P : FoldLayout j e f l}

@[expose] def sublabels (P : FoldLayout j e f l) (v : I ↪ Cuts.State (deg j))
    (z : Word n) (i : Slot I (Cuts.State (deg j)) (BundleIndex (deg j))) :=
  P.labels z (rowEmbedding v i)

theorem GridPlan.subrow_mass (h : GridPlan P n s k) (v : I ↪ Cuts.State (deg j))
    {p : Word n → ℝ} (hp : Source p k) :
    wt p (univ.filter fun x => ¬ history_regular
      (rowChecks p (sublabels P v)) (missed (deg j)) (10*(400*s)) x) ≤ 1/(2:ℝ)^(10*s+1) := by
  have copies : boundedCopies (fun i => indexWord (v i)) 1 :=
    boundedCopies.of_injective (fun _ => 0) fun _ _ eq =>
      v.injective (indexWord_inj _ (congrArg Prod.snd eq))
  have ha := h.range.width
  have small := h.low
  have names : 1+Fintype.card I ≤ 2^(3*deg j) := by
    have size := Fintype.card_le_of_injective _ v.injective
    rw [Fintype.card_fin] at size
    rw [add_comm]
    exact Nat.succ_le_of_lt (size.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
  rw [rowChecks,Fintype.card_fin]
  refine folded_steps copies (fun i => P.panel_addr (v i)) (fun i => P.panel_data (v i))
    h.ra h.rd (by rw [one_mul]; exact le_rfl) names (by omega) ?_ hp
  rw [P.widthA,P.widthD,← Nat.mul_add,← mul_assoc 10 400]
  exact h.rows

end PolylogExtractors.Mosaic

end

/-! ## Testing the complement of a candidate list -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic
open Tower Amplify

local notation "𝔽" => ZMod 2

variable {K I : Type} [Field K] [Algebra 𝔽 K] [Fintype K] [Fintype I] [LinearOrder I]
    {j e f l n s k : ℕ} {P : FoldLayout j e f l} {M : GridMixer K (deg j) e f l}
    {p q : Word n → ℝ}

theorem GridPlan.outside (plan : GridPlan P n s k) (hs : 1 ≤ s)
    (good : M.Good (2*cutoff (deg j))) (hp : Source p k) (hq : Source q k)
    (v : I ↪ Cuts.State (deg j)) :
    chance p q (fun x y => ∀ i, 0 < (M.readout (fineHit (deg j) s)
      P.labels P.labels).count x y (v i)) ≤
        8*(1-emptyRate (deg j) s)^Fintype.card I + 1/2^(10*s) := by
  let a := deg j
  have ha : 80 ≤ a := plan.range.width
  have size := plan.range.normalizer plan.high
  have spec := fine_calibration hs (by omega : 4 ≤ a) size
  have card : Fintype.card I ≤ 2^a := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ v.injective
  have mean : emptyRate a s * Fintype.card I ≤ ((400*s:ℕ):ℝ) := by
    rw [mul_comm,Nat.cast_mul,Nat.cast_ofNat]
    apply le_trans _ spec.last
    have cap : (Fintype.card I : ℝ) ≤ (2:ℝ)^a := by exact_mod_cast card
    exact mul_le_mul_of_nonneg_right cap spec.positive.le
  have law := fine_law (I := I) hs ha size (Fintype.card_fin (2^a)) plan.length
  have tail := joint_tail hp hq _ _ (plan.subrow_mass v hp) (plan.subrow_mass v hq)
  have cap := card.trans (Nat.pow_le_pow_right (by decide) (by omega : a ≤ 2*a))
  have total := hit_all (good.subrows v)
    (by rw [Fintype.card_fin]; exact law : RowLaw (fineHit a s) a (cutoff a)
      (Fintype.card (BundleIndex a)) e (emptyRate a s) (1/2^(50*a)))
    (drop_cap hp) (drop_cap hq) (sublabels P v) (sublabels P v) (by omega : 1 ≤ 400*s) mean
    (plan.range.next_row plan.high spec) (error_size (by omega) cap) tail
  exact total

end PolylogExtractors.Mosaic

end

/-! ## Failure to find enough empty rows -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic
open Tower

local notation "𝔽" => ZMod 2

variable {K : Type} [Field K] [Algebra 𝔽 K] [Fintype K]
    {j e f l n s k r : ℕ} {P : FoldLayout j e f l} {M : GridMixer K (deg j) e f l}
    {p q : Word n → ℝ}

theorem GridPlan.enough (plan : GridPlan P n s k) (eq : r*deg j = s) :
    2*r ≤ 2^deg j := by
  have ha := plan.range.width
  have len := Nat.le_mul_of_pos_right r (by omega : 0 < deg j)
  have := plan.range.normalizer plan.high
  omega

theorem GridPlan.few (plan : GridPlan P n s k) (hs : 1 ≤ s) (eq : r*deg j = s)
    (good : M.Good (2*cutoff (deg j))) (hp : Source p k) (hq : Source q k) :
    chance p q (fun x y => (emptySet P M s (x+y)).card < r) ≤ 1/2^s := by
  let a := deg j
  have ha : 80 ≤ a := plan.range.width
  have count := plan.enough eq
  let F (S : Finset (Cuts.State (deg j))) (x y : Word n) := emptySet P M s (x+y) ⊆ S
  have each : ∀ S, S.card = r → chance p q (F S) ≤ 9/2^(10*s) := by
    intro S size
    let v : ↥(Sᶜ) ↪ Cuts.State (deg j) := ⟨Subtype.val,Subtype.val_injective⟩
    have cap : 2^a ≤ 2*Fintype.card ↥(Sᶜ) := by
      rw [Fintype.card_coe,card_compl,Fintype.card_fin,size]
      unfold a
      omega
    have spec := fine_calibration hs (by omega : 4 ≤ a) (plan.range.normalizer plan.high)
    apply le_trans _ ((plan.outside hs good hp hq v).trans (spec.outside_decay cap))
    refine chance_mono (drop_cap hp) (drop_cap hq) ?_
    intro x y sub i
    apply Nat.pos_of_ne_zero
    intro h
    have no : v i ∉ S := mem_compl.mp i.property
    apply no
    apply sub
    rw [emptySet_add]
    exact mem_filter.mpr ⟨mem_univ _, h⟩
  have ub := chance_exact (F := F) (drop_cap hp) (drop_cap hq) each
  rw [Fintype.card_fin] at ub
  apply le_trans _ (ub.trans (outside_sum hs eq))
  refine chance_mono (drop_cap hp) (drop_cap hq) ?_
  intro x y small
  have cap : r ≤ (univ : Finset (Cuts.State (deg j))).card := by
    rw [card_univ,Fintype.card_fin]
    omega
  obtain ⟨S,sub,_,size⟩ := exists_subsuperset_card_eq (subset_univ _) small.le cap
  exact ⟨S,size,sub⟩

end PolylogExtractors.Mosaic

end

/-! ## The largest possible atom of a packed answer -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic
open Tower

theorem Calibration.pack_cost {n a s r : ℕ} {μ π : ℝ} (spec : Calibration a s μ π)
    (h : IndexRange n a) (low : a ≤ s) (high : s ≤ n) (eq : r*a = s) :
    10*π^r + 1/(2:ℝ)^s ≤ 2^(9*s/100)*(1/(2:ℝ)^s) := by
  have reserve : 400*s ≤ 2^lostBits a := by
    have big := h.large
    have size : 400*s ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul (by omega) high
    exact size.trans ((Nat.pow_le_pow_right (by omega) (by decide)).trans h.reserve)
  have hb : r*lostBits a *100 ≤ s := by
    have d : lostBits a *100 ≤ a :=
      (Nat.mul_le_mul_left _ (by unfold slackDen; decide : 100 ≤ slackDen)).trans
        (Nat.div_mul_le_self a _)
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ d).trans_eq eq
  have ha := h.width
  have le : (400:ℝ)*s ≤ 2^lostBits a := by exact_mod_cast reserve
  have pow := pow_le_pow_left₀ (mul_nonneg (by positivity) spec.positive.le)
    (spec.last.trans le) r
  rw [mul_pow,← pow_mul,← pow_mul,mul_comm a r,eq,mul_comm (lostBits a) r] at pow
  have lo : (1:ℝ) ≤ 2^(r*lostBits a) := one_le_pow₀ one_le_two
  have extra : (2:ℝ)^(r*lostBits a+4) ≤ 2^(9*s/100) :=
    pow_le_pow_right₀ one_le_two (by omega)
  rw [pow_add] at extra
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),add_mul,
    one_div_mul_cancel (by positivity),mul_assoc,mul_comm (π^r)]
  linarith only [pow,lo,extra]

/-- Each answer produced from at least r rows specifies r particular
rows that must have been empty. Nothing is imposed on the failure answer. -/
@[expose] def PackProperty {a s : ℕ} (r : ℕ) (pack : Finset (Cuts.State a) → Word s) : Prop :=
  ∀ w, ∃ S : Finset (Cuts.State a), S.card = r ∧
    ∀ E : Finset (Cuts.State a), r ≤ E.card → pack E = w → S ⊆ E

end PolylogExtractors.Mosaic

end
