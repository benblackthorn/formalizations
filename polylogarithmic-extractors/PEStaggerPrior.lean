module

public import Mathlib.Data.Finset.Max
public import PEStaggerGuess
import ADFibres

public section
noncomputable section

open PolylogExtractors.Compression renaming ind → flag

/-! # Discarding heavy atoms under a finite record -/

section

namespace PolylogExtractors.Stagger.Info
open ApproximateDuality Finset
open Classical

variable {Ω α β : Type} [Fintype Ω] [Fintype α]

theorem mean_map (p : Law Ω) (X : Ω → α) (f : α → ℝ) :
    mean p (fun x => f (X x)) = mean (p.map X) f :=
  sum_map p (p.map X) X (fun _ => rfl) f

theorem mean_le (p : Law Ω) {c : ℝ} {f : Ω → ℝ} (h : ∀ x, f x ≤ c) :
    mean p f ≤ c :=
  (mean_mono (p := p) (g := fun _ => c) (fun x _ => h x)).trans_eq (mean_const p c)

theorem mean_nonneg (p : Law Ω) {f : Ω → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ mean p f :=
  sum_nonneg fun x _ => mul_nonneg (p.nonneg _) (h x)

/-- The threshold for the unsmoothed distribution has one bit of slack. -/
theorem trim (p : Law Ω) {k : ℕ} {δ : ℝ} (hd : 0 ≤ δ) (f : Ω → ℝ)
    (hf : ∀ x, f x ≤ 1) (hs : ∀ q : Law Ω, Source q.mass k → mean q f ≤ δ) :
    mean p f ≤ δ + 2 * mean p (fun x => flag (1/2^(k+1) < p.mass x)) := by
  let B := fun x => 1/2^(k+1) < p.mass x
  let G := fun x => flag (¬ B x)
  let m := mean p G
  have h0 : 0 ≤ m := mean_nonneg p fun _ => flag_nonneg _
  have h1 : m ≤ 1 := mean_le p fun _ => flag_le_one _
  have total : m + mean p (fun x => flag (B x)) = 1 := by
    rw [show m = mean p G from rfl, ← mean_add]
    exact (mean_congr (g := fun _ => 1) (fun x _ => by
      by_cases b : B x <;> simp [G, flag, b])).trans (mean_const p 1)
  change mean p f ≤ δ + 2 * mean p (fun x => flag (B x))
  rcases lt_or_ge m (1/2) with hm|hm
  · linarith only [hm, total, mean_le p hf, hd]
  have hm' : 0 < m := by linarith only [hm]
  let q : Law Ω :=
    { mass := fun x => p.mass x * G x / m
      nonneg := fun x => div_nonneg (mul_nonneg (p.nonneg _) (flag_nonneg _)) hm'.le
      total := by rw [← sum_div]; exact div_self hm'.ne' }
  have hq : Source q.mass k := by
    refine ⟨q.nonneg,q.total,fun x => ?_⟩
    change p.mass x * G x / m ≤ _
    rw [div_le_iff₀ hm']
    by_cases e : B x
    · simp only [G,flag,not_true_eq_false,e,ite_false,mul_zero]
      positivity
    · rw [show G x = 1 from ite_eq_left e, mul_one]
      refine (le_of_not_gt e).trans ?_
      rw [pow_succ, ← div_div, div_eq_mul_one_div _ 2]
      exact mul_le_mul_of_nonneg_left hm (by positivity)
  have b : mean p f ≤ m * mean q f + mean p (fun x => flag (B x)) := by
    simp only [mean, q]
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    by_cases he : B x
    · simp only [G, flag, he, ite_true, not_true_eq_false, ite_false, mul_zero, zero_div,
        zero_mul, zero_add, mul_one]
      exact mul_le_of_le_one_right (p.nonneg x) (hf x)
    · simp only [G, flag, he, ite_false, not_false_eq_true, ite_true, mul_one, mul_zero, add_zero]
      rw [← mul_assoc, mul_div_cancel₀ _ hm'.ne']
  linarith only [b, total, h1, mul_le_mul_of_nonneg_left (hs q hq) h0,
    mul_le_of_le_one_left hd h1]

end PolylogExtractors.Stagger.Info

end

/-! ## Conditional form of the heavy-atom test estimate -/

section

namespace PolylogExtractors.Stagger.Info
open ApproximateDuality Finset
open Classical

variable {Ω α β : Type} [Fintype Ω] [Fintype α]
  (p : Law Ω) (X : Ω → α) (W : Ω → β)

/-- Conditional distribution of the answer for one record value. -/
@[expose] def givenLaw (v : β) := (condLaw p W v).map X

theorem given_actual {x : Ω} (hx : 0 < p.mass x) :
    (givenLaw p X W (W x)).mass (X x) = prob p X W x := by
  have hv : 0 < pmass p.mass W (W x) :=
    (atom_pos p W hx).trans_eq (atom_eq_pmass p W x)
  change pmass (condLaw p W (W x)).mass X (X x) = _
  rw [pmass, prob, atom_eq_pmass p W x, atom, sum_div]
  refine sum_congr rfl fun y _ => ?_
  rw [condLaw_mass p W hv]
  rw [@eq_comm α (X y) (X x), @eq_comm β (W y) (W x)]
  by_cases hX : X x = X y <;> by_cases hW : W x = W y <;> simp [hX,hW]

variable [Fintype β]

theorem mean_given (f : β → α → ℝ) :
    mean p (fun x => f (W x) (X x)) =
      mean (p.map W) (fun v => mean (givenLaw p X W v) (f v)) := by
  rw [mean, sum_mass_mul_fibre p W (fun v x => f v (X x))]
  refine sum_congr rfl fun v _ => ?_
  exact congrArg (fun y => pmass p.mass W v * y) (mean_map (condLaw p W v) X (f v))

theorem trim_given {k : ℕ} {δ : ℝ} (hd : 0 ≤ δ) (f : β → α → ℝ)
    (hf : ∀ v x, f v x ≤ 1)
    (hs : ∀ v (q : Law α), Source q.mass k → mean q (f v) ≤ δ) :
    mean p (fun x => f (W x) (X x)) ≤
      δ + 2 * mean p (fun x => flag (1/2^(k+1) < prob p X W x)) := by
  let bad := fun v i => flag (1/2^(k+1) < (givenLaw p X W v).mass i)
  have h : mean p (fun x => flag (1/2^(k+1) < prob p X W x)) =
      mean p (fun x => bad (W x) (X x)) :=
    mean_congr fun x hx => by dsimp only [bad]; rw [given_actual p X W hx]
  rw [h, mean_given, mean_given p X W bad]
  refine le_trans (mean_mono (p := p.map W)
    (fun v _ => trim (givenLaw p X W v) hd (f v) (hf v) (hs v))) ?_
  rw [mean_add, mean_const, mean_scale]

end PolylogExtractors.Stagger.Info

end

/-! ## Strong reads tested under an arbitrary finite input law -/

section

namespace PolylogExtractors.Stagger
open ApproximateDuality Finset Info
open Classical

variable {α β : Type} [Fintype α] [Fintype β] {n s m k : ℕ} {δ : ℝ}

/-- A centered test, including the random seed. -/
@[expose] def test (E : Word s → α → Word m) (T : Word s → Word m → ℝ) (x : α) :=
  avg fun r => T r (E r x) - avg (T r)

/-- At min-entropy `k` or higher, each `[0,1]` test seeing the seed has mean advantage at most
`δ` over uniform. -/
@[expose] def Tested (E : Word s → α → Word m) (k : ℕ) (δ : ℝ) : Prop :=
  ∀ (p : Law α), Source p.mass k →
    ∀ T : Word s → Word m → ℝ, (∀ r z, 0 ≤ T r z ∧ T r z ≤ 1) →
    mean p (test E T) ≤ δ

omit [Fintype α] in
theorem test_le (E : Word s → α → Word m) (T : Word s → Word m → ℝ)
    (hT : ∀ r z, 0 ≤ T r z ∧ T r z ≤ 1) (x : α) : test E T x ≤ 1 :=
  Avg.le fun r => (sub_le_self _ (Avg.nonneg fun z => (hT r z).1)).trans (hT r _).2

theorem test_mean (E : Word s → α → Word m) (T : Word s → Word m → ℝ) (p : Law α) :
    mean p (test E T) =
      TV.score (fair s) p.mass (fun _ _ => 1) (fun r _ => r) E T := by
  rw [Lengths.hash_score, Avg.sum]
  simp only [Avg.cmul, mean, test]

theorem tested_of_sound {E : Word s → Word n → Word m} (h : Readout.Sound E k δ) :
    Tested E k δ := by
  intro p hp T hT
  rw [test_mean]
  exact (TV.bounded hT).trans (h _ hp)

theorem sound_of_tested {E : Word s → Word n → Word m} (h : Tested E k δ) :
    Readout.Sound E k δ := by
  intro μ hμ
  let p : Law (Word n) := ⟨μ,hμ.1,hμ.2.1⟩
  obtain ⟨T,hT,eq⟩ := TV.optimal (fair s) μ (fun _ _ => 1) (fun r _ => r) E
  rw [← eq]
  exact (test_mean E T p).symm.le.trans (h p hμ T hT)

theorem source_map_inj {p : Law α} (hp : Source p.mass k)
    (g : α → β) (h : Function.Injective g) : Source (p.map g).mass k := by
  refine ⟨(p.map g).nonneg, (p.map g).total, fun y => ?_⟩
  change pmass p.mass g y ≤ _
  by_cases e : ∃ x, g x = y
  · obtain ⟨x,rfl⟩ := e
    simp only [pmass, h.eq_iff,sum_ite_eq',mem_univ,ite_true]
    exact hp.2.2 x
  · push Not at e
    simp only [pmass, e, ite_false, sum_const_zero]
    positivity

theorem tested_map {E : Word s → β → Word m} (h : Tested E k δ)
    (g : α → β) (hg : Function.Injective g) : Tested (fun r x => E r (g x)) k δ := by
  intro p hp T hT
  exact (mean_map p g (test E T)).le.trans (h _ (source_map_inj hp _ hg) _ hT)

end PolylogExtractors.Stagger

end

/-! ## Entropy of successive coordinates in either order -/

section

namespace PolylogExtractors.Stagger.Info
open ApproximateDuality Finset
open Classical

variable {Ω ι α β : Type}

/-- Restrict an indexed family to a fixed set of coordinates. -/
@[expose] def select (s : Finset ι) (X : Ω → ι → α) (x : Ω) (i : s) := X x i

theorem select_eq (s : Finset ι) (X : Ω → ι → α) (x y : Ω) :
    select s X x = select s X y ↔ ∀ i ∈ s, X x i = X y i :=
  ⟨fun h i hi => congrFun h ⟨i,hi⟩, fun h => funext fun i => h i i.property⟩

variable [Fintype Ω] (p : Law Ω) (X : Ω → ι → α) (W : Ω → β)

theorem cond_insert [DecidableEq ι] (s : Finset ι) (i : ι) :
    givenH p (select (insert i s) X) W =
      givenH p (fun x => X x i) (join (select s X) W) + givenH p (select s X) W := by
  rw [← cond_add]
  exact cond_same p fun x y _ => by simp only [select_eq, forall_mem_insert, join_eq]

theorem cond_empty : givenH p (select ∅ X) W = 0 := by
  rw [givenH, sub_eq_zero]
  refine ent_congr p _ _ fun x y => ?_
  simp [select_eq]

theorem cond_all [Fintype ι] : givenH p (select univ X) W = givenH p X W := by
  refine cond_same p fun x y _ => ?_
  rw [select_eq]
  simp [funext_iff]

theorem chain [LinearOrder ι] (s : Finset ι) :
    givenH p (select s X) W =
      ∑ i ∈ s, givenH p (fun x => X x i) (join (select (s.filter (· < i)) X) W) := by
  induction s using Finset.induction_on_max with
  | empty => rw [cond_empty, sum_empty]
  | insert i s hi ih =>
    have hni : i ∉ s := fun h => lt_irrefl i (hi i h)
    have he : (insert i s).filter (· < i) = s := by
      rw [filter_insert, ite_eq_right (lt_irrefl i), filter_eq_self.mpr hi]
    rw [cond_insert, sum_insert hni, he, ih]
    refine congrArg (_ + ·) (sum_congr rfl fun j hj => ?_)
    rw [filter_insert, ite_eq_right (not_lt_of_ge (hi j hj).le)]

theorem chain_rev [LinearOrder ι] (s : Finset ι) :
    givenH p (select s X) W =
      ∑ i ∈ s, givenH p (fun x => X x i) (join (select (s.filter (i < ·)) X) W) := by
  induction s using Finset.induction_on_min with
  | empty => rw [cond_empty, sum_empty]
  | insert i s hi ih =>
    have hni : i ∉ s := fun h => lt_irrefl i (hi i h)
    have he : (insert i s).filter (i < ·) = s := by
      rw [filter_insert, ite_eq_right (lt_irrefl i), filter_eq_self.mpr hi]
    rw [cond_insert, sum_insert hni, he, ih]
    refine congrArg (_ + ·) (sum_congr rfl fun j hj => ?_)
    rw [filter_insert, ite_eq_right (not_lt_of_ge (hi j hj).le)]

end PolylogExtractors.Stagger.Info

end

/-! ## Selecting retained coordinates by maximizing entropy minus cost -/

section

namespace PolylogExtractors.Stagger.Info
open ApproximateDuality Finset
open Classical
variable {Ω ι α β : Type} [Fintype Ω] (p : Law Ω) (X : Ω → ι → α) (W : Ω → β)

theorem selected_bound [Fintype α] {d : ℕ} (hd : Fintype.card α = 2^d) (s : Finset ι) :
    givenH p (select s X) W ≤ (d:ℝ)*s.card := by
  have hc : Fintype.card (s → α) = 2^(d*s.card) := by
    rw [Fintype.card_fun, hd, Fintype.card_coe, pow_mul]
  exact (cond_size p hc (select s X) W).trans_eq (Nat.cast_mul _ _)

/-- Choose a large subsystem in which each coordinate has small entropy
deficit given all the other retained coordinates. -/
theorem select_good [Fintype ι] [DecidableEq ι] [Fintype α] {d : ℕ}
    (hd : Fintype.card α = 2^d) {ε : ℝ} (hε : 0 < ε)
    (h : (d:ℝ)*Fintype.card ι - ε * Fintype.card ι / 4 ≤ givenH p X W) :
    ∃ s : Finset ι, 3 * Fintype.card ι ≤ 4 * s.card ∧
      ∀ i ∈ s, d - ε ≤ givenH p (fun x => X x i) (join (select (s.erase i) X) W) := by
  let f := fun s : Finset ι => givenH p (select s X) W - ((d:ℝ) - ε) * s.card
  obtain ⟨s,_,hs⟩ := exists_max_image univ f univ_nonempty
  refine ⟨s, ?_, ?_⟩
  · have hc := hs univ (mem_univ _)
    dsimp only [f] at hc
    rw [card_univ, cond_all] at hc
    have he : ε * (3 * Fintype.card ι) ≤ ε * (4 * s.card) := by
      linarith only [hc, h, selected_bound p X W hd s]
    exact_mod_cast le_of_mul_le_mul_left he hε
  · intro i hi
    have hc := hs (s.erase i) (mem_univ _)
    have he := cond_insert p X W (s.erase i) i
    rw [insert_erase hi] at he
    have ha : (s.card : ℝ) = ((s.erase i).card : ℝ) + 1 := by
      exact_mod_cast (card_erase_add_one hi).symm
    dsimp only [f] at hc
    rw [ha, he] at hc
    linarith only [hc]

end PolylogExtractors.Stagger.Info

end

/-! ## Paying for the final marked coarse interval -/

section

namespace PolylogExtractors.Stagger.Info
open ApproximateDuality Finset
open Classical
variable {Ω α β : Type} [Fintype Ω] [Fintype α]
  (p : Law Ω) (X : Ω → α) (W : Ω → β) {d : ℕ}

theorem last_mark [LinearOrder α] [Inhabited α]
    (hd : Fintype.card α = 2^d) (M : Ω → α → Prop) (hm : Gives W M) :
    mean p (fun x => flag (M x (X x))) ≤
      16 / 2^d + ((d:ℝ) - givenH p X W) + mean p (fun x => flag (∃ i, X x < i ∧ M x i)) := by
  let U := fun x => univ.filter (M x)
  let last := fun s : Finset α => if h : s.Nonempty then s.max' h else default
  have h : Gives W (fun x => last (U x)) := by
    intro x y e
    simp only [U, hm e]
  refine le_trans ?_ (add_le_add (guess p X W hd _ h) le_rfl)
  rw [← mean_add]
  refine mean_mono fun x _ => ?_
  by_cases he : M x (X x)
  · have hx : X x ∈ U x := mem_filter.mpr ⟨mem_univ _,he⟩
    have hu : (U x).Nonempty := ⟨_,hx⟩
    have hl : last (U x) = (U x).max' hu := dite_eq_left hu
    rw [hl]
    rcases (le_max' (U x) _ hx).eq_or_lt with e|e
    · rw [show flag (X x = (U x).max' hu) = 1 by simp only [flag, ite_eq_left e]]
      exact (flag_le_one _).trans (le_add_of_nonneg_right (flag_nonneg _))
    · have hq : ∃ i, X x < i ∧ M x i :=
        ⟨_, e, (mem_filter.mp (max'_mem (U x) hu)).2⟩
      rw [show flag (∃ i, X x < i ∧ M x i) = 1 by simp only [flag, ite_eq_left hq]]
      exact (flag_le_one _).trans (le_add_of_nonneg_left (flag_nonneg _))
  · rw [show flag (M x (X x)) = 0 by simp only [flag, ite_eq_right he]]
    exact add_nonneg (flag_nonneg _) (flag_nonneg _)

end PolylogExtractors.Stagger.Info

end

/-! ## Conditional information given previous letters -/

section

namespace PolylogExtractors.Stagger.Info
open ApproximateDuality Finset
open Classical

variable {Ω α β γ δ : Type} [Fintype Ω] (p : Law Ω)
  {X : Ω → α} {Y : Ω → β} {W : Ω → γ} {V : Ω → δ}

/-- Conditional predictions at one observation agree if that observation
has the same context fiber and then the same letter fiber. -/
theorem prob_local {x : Ω} (h : ∀ y, W x = W y ↔ V x = V y)
    (k : ∀ y, W x = W y → (X x = X y ↔ Y x = Y y)) :
    prob p X W x = prob p Y V x := by
  have e : atom p W x = atom p V x := by
    apply sum_congr rfl
    intro y _
    rw [h]
  have b : atom p (join X W) x = atom p (join Y V) x := by
    apply sum_congr rfl
    intro y _
    by_cases u : W x = W y
    · simp only [join_eq, k y u, h y]
    · simp [join_eq, u, mt (h y).mpr u]
  change atom p (join X W) x / atom p W x = atom p (join Y V) x / atom p V x
  rw [e, b]

theorem surprise_fixed {x : Ω} (hx : 0 < p.mass x)
    (h : ∀ y, W x = W y → X x = X y) : surprise p X W x = 0 := by
  have e : atom p (join X W) x = atom p W x := by
    apply sum_congr rfl
    intro y _
    by_cases u : W x = W y
    · simp [join_eq, u, h y u]
    · simp [join_eq, u]
  rw [surprise_eq p X W hx]
  exact sub_eq_zero.mpr (congrArg bits e.symm)

variable {ι : Type} [LinearOrder ι] [Fintype ι]

/-- All earlier letters, together with the record. -/
@[expose] def prior (X : Ω → ι → α) (W : Ω → β) (i : ι) :=
  join (select (univ.filter (· < i)) X) W

omit [Fintype Ω] in
theorem prior_eq (X : Ω → ι → α) (W : Ω → β) (i : ι) (x y : Ω) :
    prior X W i x = prior X W i y ↔ (∀ k < i, X x k = X y k) ∧ W x = W y := by
  simp only [prior, join_eq, select_eq, mem_filter, mem_univ, true_and]

/-- Surprise of one letter given the indicated record and earlier letters. -/
@[expose] def info (X : Ω → ι → α) (W : Ω → β) (i : ι) :=
  surprise p (fun x => X x i) (prior X W i)

/-- Row entropy given `W` is the sum of the expected successive surprises. -/
theorem info_sum (X : Ω → ι → α) (W : Ω → β) :
    ∑ i, mean p (info p X W i) = givenH p X W := by
  simp only [info, mean_surprise, prior]
  rw [← chain, cond_all]

end PolylogExtractors.Stagger.Info

end
