module

public import PEImageMass

public section
noncomputable section

/-! # Mass of left addresses with many agreements -/

section

open Classical

namespace PolylogExtractors.Amplify

open Finset Boxes

variable {ι X : Type} [Fintype ι] [Fintype X] {e μ : ℕ}

/-- A tuple prescribed on `I` is determined by its restriction to the complement. -/
theorem prescribed_tuple_count (z : ι → Word e) (I : Finset ι) :
    (univ.filter fun w : ι → Word e => ∀ i ∈ I, w i = z i).card ≤
      2 ^ (e * (Fintype.card ι - I.card)) := by
  let restrict (w : ι → Word e) (i : ↥(Iᶜ)) := w i
  refine le_trans (card_le_card_of_injOn restrict (fun _ _ => mem_univ _) ?_) ?_
  · intro u hu v hv h
    funext i
    by_cases hi : i ∈ I
    · exact ((mem_filter.mp hu).2 i hi).trans ((mem_filter.mp hv).2 i hi).symm
    exact congrFun h ⟨i, mem_compl.mpr hi⟩
  · have size : Fintype.card (Word e) = 2 ^ e := by simp [Word, ZMod.card]
    rw [card_univ, Fintype.card_fun, size, Fintype.card_coe, card_compl, pow_mul]

variable {p : X → ℝ} {a : X → ι → Word e}

/-- The full tuple cap also bounds the mass after fixing any set of sites. -/
theorem prescribed_mass_le (hp : ∀ x, 0 ≤ p x)
    (cap : ∀ w, wt p (univ.filter fun x => a x = w) ≤
      2 ^ μ / 2 ^ (e * Fintype.card ι))
    (z : ι → Word e) (I : Finset ι) :
    wt p (univ.filter fun x => ∀ i ∈ I, a x i = z i) ≤ 2 ^ μ / 2 ^ (e * I.card) := by
  let S := univ.filter fun x => ∀ i ∈ I, a x i = z i
  let T := univ.filter fun w : ι → Word e => ∀ i ∈ I, w i = z i
  have maps : ∀ x ∈ S, a x ∈ T :=
    fun _ hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  have size : (T.card : ℝ) ≤ 2 ^ (e * (Fintype.card ι - I.card)) := by
    exact_mod_cast prescribed_tuple_count z I
  change ∑ x ∈ S, p x ≤ _
  rw [← sum_fiberwise_of_maps_to maps]
  refine (sum_le_card_nsmul T _ ((2 : ℝ) ^ μ / 2 ^ (e * Fintype.card ι)) ?_).trans ?_
  · intro w _
    exact (up hp (filter_subset_filter _ (subset_univ S))).trans (cap w)
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right size (by positivity)).trans ?_
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity),
    mul_comm _ ((2 : ℝ) ^ μ), mul_assoc, ← pow_add, ← Nat.mul_add,
    Nat.sub_add_cancel (card_le_univ I)]

/-- Partition the exceptional objects by their exact set of agreeing sites. -/
theorem agreement_mass_le (hp : ∀ x, 0 ≤ p x)
    (cap : ∀ w, wt p (univ.filter fun x => a x = w) ≤
      2 ^ μ / 2 ^ (e * Fintype.card ι))
    (z : ι → Word e) :
    wt p (univ.filter fun x => 5 * μ < e * (univ.filter fun i => a x i = z i).card) ≤
      2 ^ Fintype.card ι * 2 ^ μ / 2 ^ (5 * μ) := by
  let agree (x : X) := univ.filter fun i => a x i = z i
  let S := univ.filter fun x => 5 * μ < e * (agree x).card
  let T := univ.filter fun I : Finset ι => 5 * μ < e * I.card
  have maps : ∀ x ∈ S, agree x ∈ T :=
    fun _ hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  have size : (T.card : ℝ) ≤ 2 ^ Fintype.card ι := by
    exact_mod_cast (card_le_univ T).trans_eq Fintype.card_finset
  change ∑ x ∈ S, p x ≤ _
  rw [← sum_fiberwise_of_maps_to maps]
  refine (sum_le_card_nsmul T _ ((2 : ℝ) ^ μ / 2 ^ (5 * μ)) ?_).trans ?_
  · intro I hI
    have sub : (S.filter fun x => agree x = I) ⊆
        univ.filter fun x => ∀ i ∈ I, a x i = z i := by
      intro x hx
      refine mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩
      rw [← (mem_filter.mp hx).2] at hi
      exact (mem_filter.mp hi).2
    refine ((up hp sub).trans (prescribed_mass_le hp cap z I)).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (mem_filter.mp hI).2.le)
  rw [nsmul_eq_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right size (by positivity)

end PolylogExtractors.Amplify

end

/-! ## A common neighborhood for two left objects with few agreements -/

section

open Classical

namespace PolylogExtractors.Amplify

open Finset Boxes

variable {X Y : Type} [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ}

/-- Cauchy–Schwarz on right objects bounds the squared edge mass by the mean
common neighborhood mass of two independent left objects. -/
theorem edge_mass_sq_le (p : X → ℝ) (hq : ∀ y, 0 ≤ q y) (mq : wt q univ ≤ 1)
    (R : X → Y → Prop) :
    (∑ x, ∑ y, if R x y then p x * q y else 0) ^ 2 ≤
      ∑ x₀, p x₀ * ∑ x, p x * wt q (univ.filter fun y => R x y ∧ R x₀ y) := by
  let d (y : Y) := wt p (univ.filter fun x => R x y)
  have edge : (∑ x, ∑ y, if R x y then p x * q y else 0) = ∑ y, q y * d y := by
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_comm (q y)]
    simp only [d, wt, sum_filter, sum_mul, ite_mul, zero_mul]
  have pairs : (∑ x₀, p x₀ * ∑ x, p x * wt q (univ.filter fun y => R x y ∧ R x₀ y)) =
      ∑ y, q y * d y ^ 2 := by
    simp only [d, wt, sum_filter, sq, sum_mul, mul_sum]
    rw [sum_comm_cycle]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x₀ _ => sum_congr rfl fun x _ => ?_
    by_cases hx : R x y
    · by_cases h₀ : R x₀ y
      · simp only [hx, h₀, and_self, ↓reduceIte]
        ac_rfl
      · simp [h₀]
    · simp [hx]
  rw [edge, pairs]
  have nn₂ (y : Y) : 0 ≤ q y * d y ^ 2 := mul_nonneg (hq y) (sq_nonneg _)
  calc
    _ ≤ (∑ y, q y) * ∑ y, q y * d y ^ 2 := by
      refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun y _ => hq y) (fun y _ => nn₂ y) ?_
      intro y _
      exact le_of_eq (by rw [mul_pow, sq (q y), mul_assoc])
    _ ≤ _ := mul_le_of_le_one_left (sum_nonneg fun y _ => nn₂ y) mq

private theorem supported_witness (hp : ∀ x, 0 ≤ p x) {f g : X → ℝ}
    (h : (∑ x, p x * f x) < ∑ x, p x * g x) :
    ∃ x, p x ≠ 0 ∧ f x < g x := by
  obtain ⟨x, _, hx⟩ := exists_lt_of_sum_lt h
  refine ⟨x, ?_, lt_of_mul_lt_mul_left hx (hp x)⟩
  intro hz
  simp [hz] at hx

/-- If each fixed left object excludes at most mass `t`, one pair outside
the exclusions retains a score above `t` whenever the mean exceeds `2 * t`. -/
private theorem select_pair (hp : ∀ x, 0 ≤ p x) (mp : wt p univ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (B : X → Finset X) (small : ∀ x₀, wt p (B x₀) ≤ t)
    (score : X → X → ℝ) (bound : ∀ x₀ x, score x₀ x ≤ 1)
    (mean : 2 * t < ∑ x₀, p x₀ * ∑ x, p x * score x₀ x) :
    ∃ x x₀, p x ≠ 0 ∧ p x₀ ≠ 0 ∧ x ∉ B x₀ ∧ t < score x₀ x := by
  have base : (∑ x₀, p x₀ * (2 * t)) ≤ 2 * t := by
    rw [← sum_mul]
    exact mul_le_of_le_one_left (by positivity) mp
  obtain ⟨x₀, hx₀, row⟩ := supported_witness hp (base.trans_lt mean)
  have cost : (∑ x, p x * (t + if x ∈ B x₀ then 1 else 0)) ≤ 2 * t := by
    simp only [mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib]
    rw [← sum_mul, Fintype.sum_extend_by_zero, two_mul]
    exact add_le_add (mul_le_of_le_one_left ht mp) (small x₀)
  obtain ⟨x, hx, win⟩ := supported_witness hp (cost.trans_lt row)
  have good : x ∉ B x₀ := by
    intro h
    rw [ite_eq_left h] at win
    exact win.not_ge ((bound x₀ x).trans (le_add_of_nonneg_left ht))
  rw [ite_eq_right good, add_zero] at win
  exact ⟨x, x₀, hx, hx₀, good, win⟩

/-- Choose two supported left objects and a common set of supported right
neighbors. Only the addresses at the controlled sites enter the selection. -/
theorem common_neighborhood {ι : Type} [Fintype ι] {e μ : ℕ} {a : X → ι → Word e}
    (hg : 0 < Fintype.card ι) (hμ : 10 * Fintype.card ι ≤ μ)
    (hp : ∀ x, 0 ≤ p x) (mp : wt p univ ≤ 1) (hq : ∀ y, 0 ≤ q y) (mq : wt q univ ≤ 1)
    (cap : ∀ w, wt p (univ.filter fun x => a x = w) ≤
      2 ^ μ / 2 ^ (e * Fintype.card ι))
    (R : X → Y → Prop) (edges : 1 / 2 ^ μ < ∑ x, ∑ y, if R x y then p x * q y else 0) :
    ∃ (x x₀ : X) (U : Finset Y), p x ≠ 0 ∧ p x₀ ≠ 0 ∧
      1 / 2 ^ (2 * μ + 1) ≤ wt q U ∧ (∀ y ∈ U, R x y ∧ R x₀ y ∧ q y ≠ 0) ∧
      e * (univ.filter fun i => a x i = a x₀ i).card ≤ 5 * μ := by
  let t := 1 / (2 : ℝ) ^ (2 * μ + 1)
  let B (x₀ : X) := univ.filter fun x =>
    5 * μ < e * (univ.filter fun i => a x i = a x₀ i).card
  let N (x₀ x : X) := univ.filter fun y => R x y ∧ R x₀ y
  have small (x₀ : X) : wt p (B x₀) ≤ t := by
    refine (agreement_mass_le hp cap (a x₀)).trans ?_
    unfold t
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have mean : 2 * t < ∑ x₀, p x₀ * ∑ x, p x * wt q (N x₀ x) := by
    have twice : 2 * t = (1 / (2 : ℝ) ^ μ) ^ 2 := by
      unfold t
      rw [pow_succ, div_pow, one_pow, ← pow_mul, Nat.mul_comm μ 2, ← mul_div_assoc,
        mul_one, div_eq_div_iff (by positivity) (by positivity), one_mul, mul_comm]
    rw [twice]
    refine lt_of_lt_of_le ?_ (edge_mass_sq_le p hq mq R)
    exact (sq_lt_sq₀ (by positivity) (le_trans (by positivity) edges.le)).mpr edges
  obtain ⟨x, x₀, hx, hx₀, good, win⟩ := select_pair hp mp (by unfold t; positivity) B small
    (fun x₀ x => wt q (N x₀ x)) (fun _ _ => (up hq (subset_univ _)).trans mq) mean
  refine ⟨x, x₀, (N x₀ x).filter fun y => q y ≠ 0, hx, hx₀, ?_, ?_, ?_⟩
  · exact win.le.trans_eq (sum_filter_ne_zero (N x₀ x)).symm
  · intro y hy
    obtain ⟨hy', hq'⟩ := mem_filter.mp hy
    exact ⟨(mem_filter.mp hy').2.1, (mem_filter.mp hy').2.2, hq'⟩
  · exact le_of_not_gt fun h => good (mem_filter.mpr ⟨mem_univ _, h⟩)

end PolylogExtractors.Amplify

end

/-! ## Counting scalar words in a set of large mass -/

section

open Classical

namespace PolylogExtractors.Amplify

open Finset Boxes

variable {ι K Y : Type} {e μ : ℕ}

/-- Count distinct addresses before applying the scalar maps. -/
theorem many_address_tuples [Fintype ι] [Fintype Y] {q : Y → ℝ}
    {b : Y → ι → Word e} {U : Finset Y} (hq : ∀ y, 0 ≤ q y)
    (cap : ∀ w, wt q (univ.filter fun y => b y = w) ≤
      2 ^ μ / 2 ^ (e * Fintype.card ι))
    (mass : 1 / 2 ^ (2 * μ + 1) ≤ wt q U) :
    2 ^ (e * Fintype.card ι) ≤ (U.image b).card * 2 ^ (3 * μ + 1) := by
  have maps : ∀ y ∈ U, b y ∈ U.image b := fun _ hy => mem_image_of_mem _ hy
  have upper : wt q U ≤ (U.image b).card • ((2 : ℝ) ^ μ / 2 ^ (e * Fintype.card ι)) := by
    rw [wt, ← sum_fiberwise_of_maps_to maps]
    refine sum_le_card_nsmul _ _ _ fun w _ => ?_
    exact (up hq (filter_subset_filter _ (subset_univ U))).trans (cap w)
  have h := mass.trans upper
  rw [nsmul_eq_mul, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, mul_assoc, ← pow_add, show μ + (2 * μ + 1) = 3 * μ + 1 by omega] at h
  exact_mod_cast h

variable [Fintype ι] [DecidableEq ι]

/-- Count tuples with one alphabet bound on a set of sites and another on its complement. -/
theorem card_le_site_product {S : Finset (ι → K)} (T : ι → Finset K)
    (D : Finset ι) {a b : ℕ} (h : ∀ x ∈ S, ∀ i, x i ∈ T i)
    (hin : ∀ i ∈ D, (T i).card ≤ a) (hout : ∀ i ∉ D, (T i).card ≤ b) :
    S.card ≤ a ^ D.card * b ^ Dᶜ.card := by
  have sub : S ⊆ Fintype.piFinset T := fun x hx => Fintype.mem_piFinset.mpr (h x hx)
  refine (card_le_card sub).trans ?_
  rw [Fintype.card_piFinset, ← prod_mul_prod_compl D]
  exact Nat.mul_le_mul (prod_le_pow_card _ _ _ hin)
    (prod_le_pow_card _ _ _ fun i hi => hout i (mem_compl.mp hi))

/-- A fixed scalar word has at most thirty choices per ordinary site.
At exceptional sites the whole address alphabet is available. -/
theorem scalar_word_fiber_le (v : ι → Word e → K) (D : Finset ι)
    (fibers : ∀ i ∉ D, ∀ z, (univ.filter fun s => v i s = z).card ≤ 30)
    (A : Finset (ι → Word e)) (z : ι → K) :
    (A.filter fun w => (fun i => v i (w i)) = z).card ≤
      2 ^ (D.card * e + 5 * Fintype.card ι) := by
  let T (i : ι) := univ.filter fun s => v i s = z i
  have hin (i : ι) (_ : i ∈ D) : (T i).card ≤ 2 ^ e :=
    (card_le_univ _).trans_eq (by simp [Word, ZMod.card])
  have hout (i : ι) (hi : i ∉ D) : (T i).card ≤ 2 ^ 5 :=
    (fibers i hi _).trans (by decide)
  refine (card_le_site_product T D ?_ hin hout).trans ?_
  · intro w hw i
    exact mem_filter.mpr ⟨mem_univ _, congrFun (mem_filter.mp hw).2 i⟩
  rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm e D.card]
  exact Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_left (Nat.mul_le_mul_left 5 (card_le_univ Dᶜ)) _)

/-- The scalar tuple lower bound in equation `many-words`, with the loss on the right. -/
theorem many_scalar_words [Fintype Y] (v : ι → Word e → K) (D : Finset ι)
    (hg : 0 < Fintype.card ι) (hμ : 10 * Fintype.card ι ≤ μ)
    (hd : D.card * e ≤ 5 * μ)
    (fibers : ∀ i ∉ D, ∀ z, (univ.filter fun s => v i s = z).card ≤ 30)
    {q : Y → ℝ} {b : Y → ι → Word e} {U : Finset Y} (hq : ∀ y, 0 ≤ q y)
    (cap : ∀ w, wt q (univ.filter fun y => b y = w) ≤
      2 ^ μ / 2 ^ (e * Fintype.card ι))
    (mass : 1 / 2 ^ (2 * μ + 1) ≤ wt q U) :
    2 ^ (e * Fintype.card ι) ≤ (U.image fun y i => v i (b y i)).card * 2 ^ (9 * μ) := by
  let F (w : ι → Word e) (i : ι) := v i (w i)
  have h := card_le_mul_card_image (f := F) (U.image b)
    (2 ^ (D.card * e + 5 * Fintype.card ι)) fun z _ =>
      scalar_word_fiber_le v D fibers _ z
  rw [image_image, mul_comm] at h
  refine (many_address_tuples hq cap mass).trans ((Nat.mul_le_mul_right _ h).trans ?_)
  rw [mul_assoc, ← pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

end PolylogExtractors.Amplify

end

/-! ## Scalar words that differ on prescribed sites -/

section

open Classical

namespace PolylogExtractors.Amplify

open Finset

/-- Choose a representative of a most frequent value of `f`. -/
theorem large_word_fiber {A B : Type} [DecidableEq B] {S : Finset A}
    (ne : S.Nonempty) (f : A → B) :
    ∃ x ∈ S, S.card ≤ (S.filter fun z => f z = f x).card * (S.image f).card := by
  obtain ⟨x, hx, best⟩ := exists_max_image S (fun x => (S.filter fun z => f z = f x).card) ne
  refine ⟨x, hx, card_le_mul_card_image S _ ?_⟩
  intro t ht
  obtain ⟨z, hz, rfl⟩ := mem_image.mp ht
  exact best z hz

variable {ι K Y : Type} [Fintype ι] [DecidableEq ι] {e μ : ℕ}

/-- When the sites outside `J` are fixed, each remaining site contributes at most `e` bits. -/
theorem scalar_words_on_sites_le (v : ι → Word e → K) (J : Finset ι) (x : ι → K)
    {S : Finset (ι → K)} (alphabet : ∀ z ∈ S, ∀ i ∈ J, z i ∈ univ.image (v i))
    (fixed : ∀ z ∈ S, ∀ i ∉ J, z i = x i) :
    S.card ≤ 2 ^ (e * J.card) := by
  let T (i : ι) := if i ∈ J then univ.image (v i) else {x i}
  have cover (z : ι → K) (hz : z ∈ S) (i : ι) : z i ∈ T i := by
    by_cases hi : i ∈ J
    · simpa only [T, ite_eq_left hi] using alphabet z hz i hi
    simp [T, hi, fixed z hz i hi]
  have hin (i : ι) (hi : i ∈ J) : (T i).card ≤ 2 ^ e := by
    rw [show T i = univ.image (v i) from ite_eq_left hi]
    exact card_image_le.trans_eq (by simp [Word, ZMod.card])
  have hout (i : ι) (hi : i ∉ J) : (T i).card ≤ 1 := by simp [T, hi]
  exact (card_le_site_product T J cover hin hout).trans_eq (by rw [one_pow, mul_one, pow_mul])

private theorem support_loss {I J : Finset ι} (sub : J ⊆ I) (hμ : 10 * Fintype.card ι ≤ μ)
    (count : 2 ^ (e * Fintype.card ι) ≤
      2 ^ (e * J.card) * 2 ^ Fintype.card ι * 2 ^ (e * Iᶜ.card) * 2 ^ (9 * μ)) :
    (I \ J).card * e ≤ 10 * μ := by
  rw [← pow_add, ← pow_add, ← pow_add, Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at count
  have total : e * (I \ J).card + e * J.card + e * Iᶜ.card = e * Fintype.card ι := by
    rw [← Nat.mul_add, card_sdiff_add_card_eq_card sub, ← Nat.mul_add, card_add_card_compl]
  rw [mul_comm]
  omega

/-- Fix the outside symbols, then take a most frequent exact difference set
from a word in that fiber. The witnesses can coincide when `I` is small. -/
theorem scalar_words_differ_on [Field K] (v : ι → Word e → K)
    {b : Y → ι → Word e} {U : Finset Y} (hμ : 10 * Fintype.card ι ≤ μ)
    (many : 2 ^ (e * Fintype.card ι) ≤
      (U.image fun y i => v i (b y i)).card * 2 ^ (9 * μ)) (I : Finset ι) :
    ∃ y ∈ U, ∃ y' ∈ U, ∃ I' ⊆ I,
      (∀ i, i ∈ I' ↔ v i (b y i) ≠ v i (b y' i)) ∧ (I \ I').card * e ≤ 10 * μ := by
  let F (y : Y) (i : ι) := v i (b y i)
  let S := U.image F
  have ne : S.Nonempty := by
    apply card_pos.mp
    exact Nat.pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) many)
  have alphabet (z : ι → K) (hz : z ∈ S) (i : ι) : z i ∈ univ.image (v i) := by
    obtain ⟨y, _, rfl⟩ := mem_image.mp hz
    exact mem_image_of_mem _ (mem_univ (b y i))
  let outside (z : ι → K) (i : ι) := if i ∈ I then 0 else z i
  have few : (S.image outside).card ≤ 2 ^ (e * Iᶜ.card) := by
    refine scalar_words_on_sites_le v Iᶜ 0 ?_ ?_
    · intro w hw i hi
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hw
      simpa [outside, mem_compl.mp hi] using alphabet z hz i
    intro w hw i hi
    obtain ⟨z, _, rfl⟩ := mem_image.mp hw
    simp [outside, notMem_compl.mp hi]
  obtain ⟨x, hx, first⟩ := large_word_fiber ne outside
  let L := S.filter fun z => outside z = outside x
  have hL : L.Nonempty := ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
  let diff (z : ι → K) := univ.filter fun i => x i ≠ z i
  obtain ⟨x', hx', second⟩ := large_word_fiber hL diff
  let J := diff x'
  have sub : J ⊆ I := by
    intro i hi
    by_contra hn
    apply (mem_filter.mp hi).2
    simpa [outside, hn] using (congrFun (mem_filter.mp hx').2 i).symm
  have small : (L.filter fun z => diff z = J).card ≤ 2 ^ (e * J.card) := by
    refine scalar_words_on_sites_le v J x ?_ ?_
    · intro z hz i _
      exact alphabet z (mem_filter.mp (mem_filter.mp hz).1).1 i
    intro z hz i hi
    by_contra hne
    apply hi
    rw [← (mem_filter.mp hz).2]
    exact mem_filter.mpr ⟨mem_univ _, Ne.symm hne⟩
  have sets : (L.image diff).card ≤ 2 ^ Fintype.card ι :=
    (card_le_univ _).trans_eq Fintype.card_finset
  have bound := first.trans (Nat.mul_le_mul (second.trans (Nat.mul_le_mul small sets)) few)
  obtain ⟨y, hy, ey⟩ := mem_image.mp hx
  obtain ⟨y', hy', ey'⟩ := mem_image.mp (mem_filter.mp hx').1
  refine ⟨y, hy, y', hy', J, sub, ?_,
    support_loss sub hμ (many.trans (Nat.mul_le_mul_right _ bound))⟩
  intro i
  change i ∈ univ.filter (fun j => x j ≠ x' j) ↔ F y i ≠ F y' i
  rw [ey, ey', mem_filter, and_iff_right (mem_univ _)]

end PolylogExtractors.Amplify

end
