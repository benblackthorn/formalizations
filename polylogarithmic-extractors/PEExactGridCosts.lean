module

public import PEJointAdviceEnvelope

public section
noncomputable section

/-! # The weighted test is the original statement on words -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick
local notation "𝔽" => ZMod 2
variable {n m d h r l p J q : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Balance

open Compression

theorem control (i : Cases) (s : Supply) (hr : r+1 ≤ i.val.T)
    (hc : ∀ {X Y : Type} (μ : X → Y → ℝ) (S : X → Finset (Word (width r (len i.val)))),
      (∀ x y, μ x y ≠ 0 → Gap r (len i.val) J (S x)) →
      HasCovers μ S (lead i.val (none : Marks r)) i.val.p)
    (hs : (reader i s).shortLaw q (H i.val))
    (he : ∀ S : Finset (Word (width r (len i.val))), Gap r (len i.val) J S →
      (reader i s).longLaw (original r (len i.val)) S J q (H i.val)) :
    Controls r (len i.val) i.val.p i.val.d (bits i.val) J (answer i.val (reader i s)) := by
  intro X Y _ _ μ ν U S ev _ e e' hg A B f hf hz
  let a := i.val
  have good (x y) (h : μ x y ≠ 0) :=
    hg x y (lt_of_le_of_ne ((abs_nonneg _).trans (ev x y)) (Ne.symm h))
  have g := general a (words a U) (lead a) A B (reader i s) port i.property hr
    ev e e' (hc μ S good) hs (fun x y h => he _ (good x y h)) f hf hz
  refine le_trans (le_of_eq ?_) g
  apply congrArg abs
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h : Start.admissible ((frame a U A B (key a)).log.atPair x y)
  · rw [ite_eq_left ((allowed a U A B x y).mp h),ite_eq_left h]
    exact congrArg (fun g : Marks r → Word a.d => ν x y * f y (g none)
      (fun j => g (some j))) (funext fun j => (reply a (reader i s) U A B x y j h).symm)
  · rw [ite_eq_right (mt (allowed a U A B x y).mpr h),ite_eq_right h]

end Balance

end PolylogExtractors.Comparison

end

/-! ## Weighted advice with one uniform algorithm -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick
local notation "𝔽" => ZMod 2
variable {n m d h r l p J q : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

open Balance

theorem weighted_advice (reads : StaggeredReads) : WeightedAdvice := by
  obtain ⟨s⟩ := supply reads
  obtain ⟨c₀,_,hc₀⟩ := has_covers
  obtain ⟨c,hc,hp,law⟩ := suitable c₀
  have hp' : 1 ≤ price c :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hp) (by decide)) (by decide)
  refine ⟨price c,hp',fun i => len i.val,fun i => bits i.val,fun i => entries i.val c,
    fun i => envelope _ hp,build_len,fun i => answer i.val (reader i s),?_,machine s⟩
  intro i r hr
  refine control i s hr ?_ (law i s).1 ((law i s).2 r)
  intro X Y μ S h
  exact hc₀ (Balance.pos i.val) (size_pair i.val) (hc.trans (count_pos i.val _)) μ S _
    (fun x y hx => cost_zero i.val _ (h x y hx))

end PolylogExtractors.Comparison

end

/-! ## Weighted advice without external hypotheses -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick
local notation "𝔽" => ZMod 2
variable {n m d h r l p J q : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

theorem advice : WeightedAdvice := weighted_advice staggered_reads

end PolylogExtractors.Comparison

end

/-! ## Evaluating tag correlations on the original input spaces -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic

variable {X Y U V : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V]

/-- Summation against the law of a reported value. -/
theorem test_map (p : X → ℝ) (a : X → U) (F : U → ℝ) :
    ∑ i, marginalLaw p a i * F i = ∑ x, p x * F (a x) :=
  History.mass_test p a F

theorem map_source {p : X → ℝ} (hp : Source p 0) (a : X → U) :
    Source (marginalLaw p a) 0 :=
  History.mass_source hp a

omit [Fintype V] in
theorem map_fiber (p : X → ℝ) (a : X → U) (b : U → V) (v : V) :
    marginalLaw (marginalLaw p a) b v = marginalLaw p (fun x => b (a x)) v := by
  simpa only [marginalLaw, mul_ite, mul_one, mul_zero] using
    test_map p a (fun i => if b i = v then 1 else 0)

theorem test_maps (p : X → ℝ) (q : Y → ℝ) (a : X → U) (b : Y → V) (F : U → V → ℝ) :
    (∑ i, ∑ j, marginalLaw p a i * marginalLaw q b j * F i j) =
      ∑ x, ∑ y, p x * q y * F (a x) (b y) := by
  simp only [mul_assoc, ← mul_sum, test_map]

variable {e f l h g : ℕ} {mul : Word f → Word f → Word f}
  {c : Word (e/2) → Word e → Word f}

/-- Product of binary character values on the tagged products of sitewise sums. -/
@[expose] def tagPhase (mul : Word f → Word f → Word f) (c : Word (e/2) → Word e → Word f)
    (i : Fin h ↪ Word (e/2)) (β : Fin h → Word f →ₗ[ZMod 2] ZMod 2)
    (x y : TagInput e f l h) : ℝ :=
  ∏ j, sign (β j (taggedProduct mul c (i j) (x j + y j)) = 0)

/-- The two inputs may supply addresses and data through different maps.
    The marginal bounds apply only on the selected half. -/
theorem tag_maps (hc : TagCorrelation l mul c) (hg : 1 ≤ g) (he : g = (h+1)/2)
    (hw : 2*g ≤ 2^(e/2)) (i : Fin h ↪ Word (e/2)) (G : Fin g ↪ Fin h)
    (β : Fin h → Word f →ₗ[ZMod 2] ZMod 2) (hb : ∀ j, β j ≠ 0)
    (p : X → ℝ) (q : Y → ℝ) (a : X → TagInput e f l h) (b : Y → TagInput e f l h)
    (ha : TagCaps G (marginalLaw p a)) (hd : TagCaps G (marginalLaw q b)) :
    |∑ x, ∑ y, p x * q y * tagPhase mul c i β (a x) (b y)| ≤
      (2:ℝ)^(-(tagSlack * g * e / 2)) := by
  rw [← test_maps p q a b (tagPhase mul c i β), ← Real.norm_eq_abs, ← Complex.norm_real]
  have corr := hc h g hg he hw i G β _ _ (fun _ => 1) (fun _ => 1) hb ha hd
    (by simp) (by simp)
  simpa only [tagPhase, sign, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod,
    apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_neg, mul_one] using corr

end PolylogExtractors.Mosaic

end

/-! ## A correlation bound on a passing rectangle -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic
open Boxes

variable {X Y : Type} [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ}
  {S : Finset X} {T : Finset Y} {e f l h g : ℕ}

/-- Small sides already give the required error; large sides can
be normalized and estimated by a product-law test. -/
theorem trim_rectangle {δ : ℝ} (hd : 0 < δ) (M : X → Y → ℝ)
    (hm : ∀ x y, |M x y| = 1) (hp : Source p 0) (hq : Source q 0)
    (big : δ ≤ wt p S → δ ≤ wt q T →
      |∑ x, ∑ y, cond p S x * cond q T y * M x y| ≤ δ) :
    |onBox p q (S,T) M| ≤ δ := by
  have small : |onBox p q (S,T) M| ≤ wt p S * wt q T := by
    rw [← side_product]
    unfold boxMass onBox
    refine (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun x _ =>
      (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun y _ => ?_
    rw [abs_mul, hm, abs_of_nonneg (mul_nonneg (hp.1 x) (hq.1 y))]
  have u : wt p S ≤ 1 := (up hp.1 (subset_univ S)).trans_eq hp.2.1
  have v : wt q T ≤ 1 := (up hq.1 (subset_univ T)).trans_eq hq.2.1
  have a := mul_le_of_le_one_right (nn hp.1 S) v
  have b := mul_le_of_le_one_left (nn hq.1 T) u
  rcases le_total δ (wt p S) with s|s
  · rcases le_total δ (wt q T) with t|t
    · have bound := big s t
      have pos := mul_pos (hd.trans_le s) (hd.trans_le t)
      rw [restrict_box, abs_div, abs_of_pos pos, div_le_iff₀ pos] at bound
      exact bound.trans (mul_le_of_le_one_right hd.le (a.trans u))
    exact small.trans (b.trans t)
  exact small.trans (a.trans s)

/-- Error allowance decaying exponentially in the selected sites' total address length. -/
@[expose] def tagError (g e : ℕ) : ℝ := (2:ℝ)^(-(tagSlack * g * e / 2))

/-- Marginal mass cap before conditioning, including the factor `tagError g e`. -/
@[expose] def rawBound (g e w : ℕ) : ℝ :=
  (2:ℝ)^(-((1-tagSlack) * g * w)) * tagError g e

theorem tagError_pos (g e : ℕ) : 0 < tagError g e := by unfold tagError; positivity

/-- Caps before normalization. They include the cost of discarding
a side of the rectangle. -/
@[expose] def RawCaps (p : X → ℝ) (S : Finset X) (G : Fin g ↪ Fin h)
    (a : X → TagInput e f l h) : Prop :=
  (∀ z : Fin g → Word e, wt p (S.filter fun x => (fun j => (a x (G j)).1) = z) ≤
    rawBound g e e) ∧
  (∀ z : Fin g → TagData f l, wt p (S.filter fun x => (fun j => (a x (G j)).2) = z) ≤
    rawBound g e (2*f*l))

omit [Fintype X] in
theorem refilter {P : X → Prop} {d d' : DecidablePred P} {r : ℝ}
    (h : wt p (@Finset.filter X P d S) ≤ r) :
    wt p (@Finset.filter X P d' S) ≤ r := by
  rwa [Subsingleton.elim d' d]

private theorem raw_map {U V : Type} [Fintype U] {a : X → U} {b : U → V}
    (v : V) {w : ℕ} (hs : tagError g e ≤ wt p S)
    (hv : wt p (S.filter fun x => b (a x) = v) ≤ rawBound g e w) :
    marginalLaw (marginalLaw (cond p S) a) b v ≤ (2:ℝ)^(-((1-tagSlack) * g * w)) := by
  rw [map_fiber, marginalLaw, restrict_test, div_le_iff₀ ((tagError_pos _ _).trans_le hs)]
  exact hv.trans (mul_le_mul_of_nonneg_left hs (by positivity))

theorem RawCaps.normalize {G : Fin g ↪ Fin h} {a : X → TagInput e f l h}
    (ha : RawCaps p S G a) (hp : Source p 0) (hs : tagError g e ≤ wt p S) :
    TagCaps G (marginalLaw (cond p S) a) :=
  ⟨map_source (is_source hp.1 ((tagError_pos _ _).trans_le hs)) a,
    fun z => raw_map z hs (refilter (ha.1 z)),
    fun z => raw_map z hs (refilter (ha.2 z))⟩

theorem tag_box {mul : Word f → Word f → Word f} {c : Word (e/2) → Word e → Word f}
    (hc : TagCorrelation l mul c) (hg : 1 ≤ g) (he : g = (h+1)/2)
    (hw : 2*g ≤ 2^(e/2)) (i : Fin h ↪ Word (e/2)) (G : Fin g ↪ Fin h)
    (β : Fin h → Word f →ₗ[ZMod 2] ZMod 2) (hb : ∀ j, β j ≠ 0)
    (a : X → TagInput e f l h) (b : Y → TagInput e f l h)
    (hp : Source p 0) (hq : Source q 0) (ha : RawCaps p S G a) (hd : RawCaps q T G b) :
    |onBox p q (S,T) (fun x y => tagPhase mul c i β (a x) (b y))| ≤ tagError g e := by
  refine trim_rectangle (tagError_pos _ _) _ ?_ hp hq ?_
  · intro x y
    unfold tagPhase
    rw [abs_prod]
    exact prod_eq_one fun j _ => by unfold sign; split <;> simp
  exact fun s t => tag_maps hc hg he hw i G β hb _ _ a b
    (ha.normalize hp s) (hd.normalize hq t)

end PolylogExtractors.Mosaic

end

/-! ## Counting enough surviving tags on one path -/

section

namespace PolylogExtractors.Mosaic

variable {D m u r h g v e : ℕ}

theorem slack_nn : 0 ≤ tagSlack := by unfold tagSlack; positivity

theorem three_masks (size : 100*(m:ℝ) ≤ tagSlack*D) : 3*m ≤ D := by
  have hs : tagSlack ≤ 1 := by unfold tagSlack; norm_num
  have : 3*(m:ℝ) ≤ D := by
    linarith only [size, mul_le_of_le_one_left (Nat.cast_nonneg D) hs, Nat.cast_nonneg (α := ℝ) m]
  exact_mod_cast this

/-- There are h active sites on u rows, v surviving bundle sites
on r chosen rows, and g sites to prescribe. -/
theorem enough_sites (size : 100*(m:ℝ) ≤ tagSlack*D)
    (lower : u*D ≤ h + u*m) (upper : h ≤ u*(D+m))
    (survive : r*D ≤ v + r*m) (hr : r = (u+1)/2) (hg : g = (h+1)/2) :
    u*D ≤ 3*g ∧ 25*((g:ℝ) - ↑(min g v)) ≤ tagSlack*g := by
  have hD := three_masks size
  have a := Nat.mul_le_mul_left u hD
  have b := Nat.mul_le_mul_left r hD
  have c := Nat.mul_le_mul_right (D+m) (show u ≤ 2*r by omega)
  rw [← mul_assoc, mul_comm u 3, mul_assoc] at a
  rw [← mul_assoc, mul_comm r 3, mul_assoc] at b
  rw [mul_assoc, mul_add r] at c
  constructor
  · omega
  rcases le_total g v with s|s
  · rw [min_eq_left s, sub_self, mul_zero]
    exact mul_nonneg slack_nn (Nat.cast_nonneg g)
  rw [min_eq_right s]
  have lo : (r:ℝ)*D ≤ 2*g := by exact_mod_cast (show r*D ≤ 2*g by omega)
  have gap : (g:ℝ) ≤ v + 2*(r:ℝ)*m := by
    exact_mod_cast (show g ≤ v + 2*r*m by rw [mul_assoc]; omega)
  linarith only [gap, mul_le_mul_of_nonneg_left size (Nat.cast_nonneg r),
    mul_le_mul_of_nonneg_left lo slack_nn]

/-- The error charged to each active row. -/
@[expose] def rowError (D e : ℕ) : ℝ := (2:ℝ)^(-(tagSlack * D * e / 6))

theorem tag_to_rows (h : u*D ≤ 3*g) : tagError g e ≤ rowError D e ^ u := by
  unfold tagError rowError
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h' : (u:ℝ)*D ≤ 3*g := by exact_mod_cast h
  linarith only [mul_le_mul_of_nonneg_right h' (mul_nonneg slack_nn (Nat.cast_nonneg e))]

end PolylogExtractors.Mosaic

end

/-! ## Room for the two row thresholds and their comparison error -/

section

namespace PolylogExtractors.Mosaic

/-- The odd cutoff meets the 128*a hypothesis of the uniform moment
bound. The column count in a product of two truncated tests is 2*t. -/
@[expose] def cutoff (a : ℕ) := 128*a+1

/-- Since tagSlack is the reciprocal of an integer, no rounding is needed. -/
@[expose] def bundleCount (a : ℕ) := 200 * cutoff a * 3^36

theorem cutoff_spec (a : ℕ) : 128*a ≤ cutoff a ∧ Odd (cutoff a) ∧
    100*((2*cutoff a:ℕ):ℝ) ≤ tagSlack*bundleCount a := by
  refine ⟨Nat.le_succ _, ⟨64*a,by unfold cutoff; omega⟩, ?_⟩
  unfold tagSlack bundleCount
  push_cast
  apply le_of_eq
  ring

private theorem fits_linear {a : ℕ} (ha : 80 ≤ a) :
    25800 * 3^36 * a ≤ 2^a := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih =>
    rw [pow_succ, Nat.mul_succ]
    have c : 25800 * 3^36 ≤ 25800 * 3^36 * a :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega

theorem cutoff_fits {a : ℕ} (ha : 80 ≤ a) :
    2 * cutoff a ≤ 2^a ∧ bundleCount a ≤ 2^a := by
  have cap := fits_linear ha
  have sz : cutoff a ≤ 129*a := by unfold cutoff; omega
  have right : bundleCount a ≤ 2^a := by
    have b := Nat.mul_le_mul_right (3^36) (Nat.mul_le_mul_left 200 sz)
    exact b.trans ((by ring : 200*(129*a)*3^36 = 25800*3^36*a).trans_le cap)
  have lo : 2 * cutoff a ≤ 200 * cutoff a * 3^36 := by omega
  exact ⟨lo.trans right,right⟩

theorem cutoff_tail {a : ℕ} (ha : 1 ≤ a) :
    16 / (2:ℝ)^(cutoff a/2) ≤ 1/2^(50*a) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    show (16:ℝ) = 2^4 by norm_num, ← pow_add]
  exact pow_le_pow_right₀ one_le_two (by unfold cutoff; omega)

/-- A sufficient degree is e = 2*3^41*a, corresponding to c = 42:
tagSlack * e = 486*a, while the cell loss needs only 318*a. -/
theorem address_room (a : ℕ) : 318*(a:ℝ) ≤ tagSlack*((2*3^41*a:ℕ):ℝ) := by
  unfold tagSlack
  push_cast
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)

end PolylogExtractors.Mosaic

end
