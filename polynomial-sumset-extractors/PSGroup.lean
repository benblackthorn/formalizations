module

public import PSBlocks
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Sampling disjoint coordinate groups by balancing conditional information. -/

public section
noncomputable section
open Classical
open Finset
namespace PolynomialSums

section Balance

variable {α β ι : Type} [Fintype β] [DecidableEq β]

private lemma retain_three_quarters (S : Finset α) (f : α → ℝ) (hf : ∀ x ∈ S, 0 ≤ f x)
    {r : ℝ} (hr : 0 < r) (h : 4 * ∑ x ∈ S, f x ≤ S.card * r) :
    3 * S.card ≤ 4 * (S.filter fun x => f x ≤ r).card := by
  let E := S.filter fun x => ¬ f x ≤ r
  have he : E.card * r ≤ ∑ x ∈ S, f x := by
    calc
      _ = ∑ _x ∈ E, r := by simp
      _ ≤ ∑ x ∈ E, f x :=
        sum_le_sum fun x hx => le_of_not_ge (mem_filter.mp hx).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x hx _ => hf x hx
  have hcard : 4 * E.card ≤ S.card := by
    have hmul : (4 * (E.card : ℝ)) * r ≤ S.card * r := by linarith
    exact_mod_cast (mul_le_mul_iff_left₀ hr).mp hmul
  have hsum : (S.filter fun x => f x ≤ r).card + E.card = S.card :=
    card_filter_add_card_filter_not _
  omega

-- Summing these coefficients against a row gives the load times the number
-- of colors, minus the total weight of the row.
private def offset (b c : β) : ℝ :=
  (if b = c then (Fintype.card β : ℝ) else 0) - 1

private lemma mean_square (c : β) (w z : ℝ) :
    ∑ b : β, (offset b c * w + z) ^ 2 ≤
      (Fintype.card β : ℝ) * z ^ 2 + (Fintype.card β : ℝ) ^ 2 * w ^ 2 := by
  let q : ℝ := Fintype.card β
  have h (b : β) : (offset b c * w + z) ^ 2 =
      (z - w) ^ 2 + if b = c then ((q - 1) * w + z) ^ 2 - (z - w) ^ 2 else 0 := by
    by_cases hb : b = c <;> simp [offset, hb, q]
    ring
  simp only [h, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, Fintype.sum_ite_eq']
  dsimp [q]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card β)) (sq_nonneg w)]

private lemma balance_step [Nonempty β] (S : Finset α) (w : α → ℝ) (z : α → β → ℝ) :
    ∃ b : β, ∑ x ∈ S, ∑ c : β, (offset b c * w x + z x c) ^ 2 ≤
      (∑ x ∈ S, ∑ c : β, z x c ^ 2) + (Fintype.card β : ℝ) ^ 2 * ∑ x ∈ S, w x ^ 2 := by
  let q : ℝ := Fintype.card β
  have havg : ∑ b : β, ∑ x ∈ S, ∑ c : β, (offset b c * w x + z x c) ^ 2 ≤
      ∑ _b : β, ((∑ x ∈ S, ∑ c : β, z x c ^ 2) + q ^ 2 * ∑ x ∈ S, w x ^ 2) := by
    rw [sum_comm, sum_const, card_univ, nsmul_eq_mul, mul_sum, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [sum_comm]
    apply (sum_le_sum fun c _ => mean_square c (w x) (z x c)).trans
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_add]
  obtain ⟨b, _, hb⟩ := exists_le_of_sum_le univ_nonempty havg
  exact ⟨b, hb⟩

private lemma balance_squares [Nonempty β] (I : Finset ι) (S : Finset α)
    (w : α → ι → ℝ) :
    ∃ g : ι → β, (∑ x ∈ S, ∑ c : β, (∑ i ∈ I, offset (g i) c * w x i) ^ 2) ≤
      (Fintype.card β : ℝ) ^ 2 * ∑ x ∈ S, ∑ i ∈ I, w x i ^ 2 := by
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨b⟩ := ‹Nonempty β›
    exact ⟨fun _ => b, by simp⟩
  | @insert i I hi ih =>
    obtain ⟨g, hg⟩ := ih
    obtain ⟨b, hb⟩ := balance_step S (fun x => w x i)
      (fun x c => ∑ j ∈ I, offset (g j) c * w x j)
    refine ⟨Function.update g i b, ?_⟩
    have hup (x : α) (c : β) :
        ∑ j ∈ insert i I, offset (Function.update g i b j) c * w x j =
          offset b c * w x i + ∑ j ∈ I, offset (g j) c * w x j := by
      rw [sum_insert hi, Function.update_self]
      congr 1
      exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
    simp only [hup, sum_insert hi, sum_add_distrib, mul_add]
    apply hb.trans
    rw [add_comm]
    exact add_le_add le_rfl hg

/-- When every weight is small, one coloring puts at least half the mean weight
in every color for at least three quarters of the rows. -/
private lemma balance_weights [Nonempty β] [Fintype ι] (S : Finset α)
    (w : α → ι → ℝ) {W : ℝ} (hW : 0 < W)
    (htot : ∀ x ∈ S, ∑ i, w x i = W)
    (hpos : ∀ x ∈ S, ∀ i, 0 ≤ w x i)
    (hsmall : ∀ x ∈ S, ∀ i, 16 * (Fintype.card β : ℝ) ^ 2 * w x i ≤ W) :
    ∃ (T : Finset α) (g : ι → β), T ⊆ S ∧ 3 * S.card ≤ 4 * T.card ∧
      ∀ x ∈ T, ∀ c : β, W ≤ 2 * (Fintype.card β : ℝ) * ∑ i with g i = c, w x i := by
  let q : ℝ := Fintype.card β
  obtain ⟨g, hg⟩ := balance_squares (β := β) univ S w
  let err (x : α) (c : β) := ∑ i, offset (g i) c * w x i
  let f (x : α) := ∑ c, err x c ^ 2
  have hbound : 4 * ∑ x ∈ S, f x ≤ S.card * (W ^ 2 / 4) := by
    have he : 16 * q ^ 2 * (∑ x ∈ S, ∑ i, w x i ^ 2) ≤ S.card * W ^ 2 := by
      rw [mul_sum, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun x hx => ?_
      rw [mul_sum, sq W, ← htot x hx, mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [sq (w x i), ← mul_assoc, htot x hx]
      exact mul_le_mul_of_nonneg_right (hsmall x hx i) (hpos x hx i)
    change (∑ x ∈ S, f x) ≤ q ^ 2 * _ at hg
    linarith
  let T := S.filter fun x => f x ≤ W ^ 2 / 4
  have hf (x : α) (_ : x ∈ S) : 0 ≤ f x := sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨T, g, filter_subset _ _, retain_three_quarters S f hf (by positivity) hbound, ?_⟩
  intro x hx c
  obtain ⟨hxS, hxerr⟩ := mem_filter.mp hx
  have hc : err x c ^ 2 ≤ W ^ 2 / 4 :=
    (single_le_sum (f := fun b => err x b ^ 2) (fun _ _ => sq_nonneg _) (mem_univ c)).trans hxerr
  have hid : err x c = q * (∑ i with g i = c, w x i) - W := by
    simp only [err, offset, sub_mul, one_mul, sum_sub_distrib, htot x hxS, ite_mul, zero_mul,
      q, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [hid] at hc
  change W ≤ 2 * q * _
  nlinarith [sq_nonneg (q * (∑ i with g i = c, w x i) - W / 2)]

end Balance

section Prefix

variable {a : ℕ}

private def front (n : ℕ) (x : V a) : V a :=
  fun i => if i.val < n then x i else 0

private lemma front_eq {n : ℕ} {x y : V a} :
    front n x = front n y ↔ ∀ i : Fin a, i.val < n → x i = y i := by
  constructor
  · intro h i hi
    simpa [front, hi] using congrFun h i
  · intro h
    ext i
    by_cases hi : i.val < n <;> simp [front, hi, h]

private lemma front_mono {m n : ℕ} {x y : V a} (hm : m ≤ n) (h : front n x = front n y) :
    front m x = front m y :=
  front_eq.mpr fun i hi => front_eq.mp h i (hi.trans_le hm)

private lemma front_succ (i : Fin a) (x y : V a) :
    front (i.val + 1) x = front (i.val + 1) y ↔ front i.val x = front i.val y ∧ x i = y i := by
  constructor
  · intro h
    exact ⟨front_mono (Nat.le_succ _) h, front_eq.mp h i (Nat.lt_succ_self _)⟩
  · rintro ⟨h, hi⟩
    refine front_eq.mpr fun j hj => ?_
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | hj'
    · exact front_eq.mp h j hj'
    · rw [Fin.ext hj', hi]

private def mass (S : Finset (V a)) (n : ℕ) (x : V a) : ℝ :=
  (S.filter fun z => front n z = front n x).card

private lemma mass_pos {S : Finset (V a)} {x : V a} (hx : x ∈ S) (n : ℕ) :
    0 < mass S n x := by
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩)

-- The reciprocal of the conditional probability of the observed bit.
private def ratio (S : Finset (V a)) (x : V a) (i : Fin a) : ℝ :=
  mass S i.val x / mass S (i.val + 1) x

private lemma one_le_ratio {S : Finset (V a)} {x : V a} (hx : x ∈ S) (i : Fin a) :
    1 ≤ ratio S x i := by
  apply (one_le_div (mass_pos hx (i.val + 1))).mpr
  exact Nat.cast_le.mpr <| card_le_card <| monotone_filter_right S fun z _ hz =>
    ((front_succ i z x).mp hz).1

private lemma ratio_eq (S : Finset (V a)) {x y : V a} {n : ℕ} (h : front n x = front n y)
    (i : Fin a) (hi : i.val < n) : ratio S x i = ratio S y i := by
  unfold ratio mass
  simp only [front_mono hi.le h, front_mono (Nat.succ_le_of_lt hi) h]

private lemma sum_log_ratio {S : Finset (V a)} {k : ℕ} (hS : S.card = 2 ^ k)
    {x : V a} (hx : x ∈ S) :
    ∑ i, Real.log (ratio S x i) = k * Real.log 2 := by
  have hzero : mass S 0 x = S.card := by
    have h (z : V a) : front 0 z = front 0 x := front_eq.mpr fun i hi => by omega
    simp [mass, h]
  have hlast : mass S a x = 1 := by
    have h (z : V a) : front a z = z := by
      ext i
      simp [front, i.isLt]
    simp [mass, h, filter_eq', hx]
  calc
    _ = ∑ i : Fin a, (Real.log (mass S i.val x) - Real.log (mass S (i.val + 1) x)) :=
      sum_congr rfl fun i _ => Real.log_div (mass_pos hx _).ne' (mass_pos hx _).ne'
    _ = Real.log (mass S 0 x) - Real.log (mass S a x) := by
      rw [Fin.sum_univ_eq_sum_range (fun n =>
        Real.log (mass S n x) - Real.log (mass S (n + 1) x)), sum_range_sub' (fun n =>
        Real.log (mass S n x))]
    _ = _ := by simp [hzero, hlast, hS, Real.log_pow]

private lemma force_bit (S : Finset (V a)) (i : Fin a) (b : F) (f : V a → ℝ)
    (hf : ∀ x ∈ S, 0 ≤ f x)
    (hfront : ∀ x y, front i.val x = front i.val y → f x = f y) :
    ∑ x ∈ S with x i = b, ratio S x i * f x ≤ ∑ x ∈ S, f x := by
  rw [← sum_fiberwise _ (front i.val), ← sum_fiberwise S (front i.val)]
  refine sum_le_sum fun p _ => ?_
  let T := (S.filter fun x => x i = b).filter fun x => front i.val x = p
  rcases T.eq_empty_or_nonempty with ht | ⟨x, hx⟩
  · rw [show (S.filter fun x => x i = b).filter (fun x => front i.val x = p) = ∅ from ht,
      sum_empty]
    exact sum_nonneg fun z hz => hf z (mem_filter.mp hz).1
  obtain ⟨hxb, hxp⟩ := mem_filter.mp hx
  obtain ⟨hxS, hxi⟩ := mem_filter.mp hxb
  subst p b
  have he :
      ((S.filter fun z => z i = x i).filter fun z => front i.val z = front i.val x) =
        S.filter fun z => front (i.val + 1) z = front (i.val + 1) x := by
    ext z
    simp only [mem_filter, front_succ, and_assoc, and_left_comm, and_comm]
  rw [he]
  have hc (n : ℕ) (g : V a → ℝ)
      (hg : ∀ z, front n z = front n x → g z = g x) :
      ∑ z ∈ S with front n z = front n x, g z = mass S n x * g x := by
    rw [mass, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun z hz => hg z (mem_filter.mp hz).2
  rw [hc (i.val + 1) (fun z => ratio S z i * f z) (fun z hz => by
    rw [ratio_eq S hz i (Nat.lt_succ_self _), hfront z x (front_mono (Nat.le_succ _) hz)]),
    hc i.val f (fun z => hfront z x)]
  rw [ratio, ← mul_assoc, mul_div_cancel₀ _ (mass_pos hxS _).ne']

/-- Prescribing bits removes their conditional probabilities. The sum of the
resulting weights on the matching words is at most the original total mass. -/
private lemma force_pattern (S : Finset (V a)) (I : Finset (Fin a)) (y : V a) :
    ∑ x ∈ S with ∀ i ∈ I, x i = y i, ∏ i ∈ I, ratio S x i ≤ (S.card : ℝ) := by
  induction I using Finset.induction_on_max with
  | empty => simp
  | insert i I hlt ih =>
    have hi : i ∉ I := fun h => lt_irrefl _ (hlt i h)
    let f (x : V a) := if ∀ j ∈ I, x j = y j then ∏ j ∈ I, ratio S x j else 0
    have hf (x : V a) (hx : x ∈ S) : 0 ≤ f x := by
      dsimp [f]
      split
      · exact prod_nonneg fun j _ => le_trans zero_le_one (one_le_ratio hx j)
      · exact le_rfl
    have hfront (x z : V a) (h : front i.val x = front i.val z) : f x = f z := by
      have he : (∀ j ∈ I, x j = y j) ↔ ∀ j ∈ I, z j = y j := by
        apply forall_congr'
        intro j
        apply forall_congr'
        intro hj
        rw [front_eq.mp h j (hlt j hj)]
      have hp : ∏ j ∈ I, ratio S x j = ∏ j ∈ I, ratio S z j :=
        prod_congr rfl fun j hj => ratio_eq S h j (hlt j hj)
      simp only [f, he, hp]
    rw [sum_filter] at ih
    apply le_trans _ ((force_bit S i (y i) f hf hfront).trans ih)
    rw [sum_filter, sum_filter]
    refine sum_le_sum fun x _ => ?_
    simp only [prod_insert hi, f, forall_mem_insert, mul_ite, mul_zero, ite_and]
    exact le_rfl

private lemma total_ratio (S : Finset (V a)) (i : Fin a) :
    ∑ x ∈ S, ratio S x i ≤ 2 * S.card := by
  have hb (b : F) : ∑ x ∈ S with x i = b, ratio S x i ≤ (S.card : ℝ) := by
    simpa using force_bit S i b (fun _ => 1) (fun _ _ => zero_le_one) (fun _ _ _ => rfl)
  rw [← sum_fiberwise S (fun x => x i)]
  apply (sum_le_sum fun b _ => hb b).trans
  simp [F, ZMod.card]

end Prefix

private lemma log_bound {d : ℕ} (hd : 0 < d) {M : ℝ} (hM : 0 < M) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 0 < k →
      M * Real.log (8 * (k : ℝ) ^ d) ≤ k * Real.log 2 := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let t := Real.log 2 / (2 * M * d)
  have ht : 0 < t := by
    unfold t
    positivity
  have ht' : t * (2 * M * d) = Real.log 2 := div_mul_cancel₀ _ (by positivity)
  obtain ⟨K, hK⟩ := exists_nat_gt (M * (Real.log 8 - d * Real.log t) / (Real.log 2 / 2))
  refine ⟨K, fun k hk hkpos => ?_⟩
  have hk' : 0 < (k : ℝ) := by positivity
  have hconst := (div_lt_iff₀ (by positivity : 0 < Real.log 2 / 2)).mp
    (hK.trans_le (Nat.cast_le.mpr hk))
  have hlin := Real.log_le_sub_one_of_pos (mul_pos ht hk')
  rw [Real.log_mul ht.ne' hk'.ne'] at hlin
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have hslope := congrArg (fun u : ℝ => u * k) ht'
  have hlog : Real.log k ≤ t * k - Real.log t := by linarith only [hlin]
  linarith only [hconst, hslope, mul_le_mul_of_nonneg_left hlog
    (show 0 ≤ M * d by positivity)]

section Groups

variable {a k : ℕ}

private lemma bounded_words (S : Finset (V a)) (ha : 0 < a) :
    ∃ U ⊆ S, 3 * S.card ≤ 4 * U.card ∧
      ∀ x ∈ U, ∀ i, ratio S x i ≤ 8 * a := by
  let f (x : V a) := ∑ i, ratio S x i
  have hn (x : V a) (hx : x ∈ S) (i : Fin a) : 0 ≤ ratio S x i :=
    le_trans zero_le_one (one_le_ratio hx i)
  have hsum : 4 * ∑ x ∈ S, f x ≤ S.card * (8 * a : ℝ) := by
    unfold f
    rw [sum_comm]
    have hle := sum_le_sum (s := univ) (fun i _ => total_ratio S i)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
    linarith
  have hf (x : V a) (hx : x ∈ S) : 0 ≤ f x := sum_nonneg fun i _ => hn x hx i
  refine ⟨_, filter_subset _ _, retain_three_quarters S f hf (by positivity) hsum, ?_⟩
  intro x hx i
  obtain ⟨hxS, hfx⟩ := mem_filter.mp hx
  exact (single_le_sum (f := ratio S x) (fun j _ => hn x hxS j) (mem_univ i)).trans hfx

private lemma pattern_count {S T : Finset (V a)} (hT : T ⊆ S) (hsize : S.card ≤ 2 * T.card)
    (I : Finset (Fin a)) (m : ℕ)
    (h : ∀ x ∈ T, (m + 1 : ℝ) * Real.log 2 ≤ ∑ i ∈ I, Real.log (ratio S x i))
    (y : V a) : (T.filter fun x => ∀ i ∈ I, x i = y i).card * 2 ^ m ≤ T.card := by
  let P (x : V a) := ∀ i ∈ I, x i = y i
  have hprod (x : V a) (hx : x ∈ S) (i : Fin a) : 0 < ratio S x i :=
    lt_of_lt_of_le zero_lt_one (one_le_ratio hx i)
  have hmass : (T.filter P).card * (2 : ℝ) ^ (m + 1) ≤ S.card := by
    calc
      _ = ∑ x ∈ T with P x, (2 : ℝ) ^ (m + 1) := by simp
      _ ≤ ∑ x ∈ T with P x, ∏ i ∈ I, ratio S x i := by
        refine sum_le_sum fun x hx => ?_
        have hxt := (mem_filter.mp hx).1
        have hp (i : Fin a) (_ : i ∈ I) := hprod x (hT hxt) i
        apply (Real.log_le_log_iff (by positivity) (prod_pos hp)).mp
        rw [Real.log_pow, Real.log_prod (fun i hi => (hp i hi).ne'), Nat.cast_add, Nat.cast_one]
        exact h x hxt
      _ ≤ ∑ x ∈ S with P x, ∏ i ∈ I, ratio S x i :=
        sum_le_sum_of_subset_of_nonneg (filter_subset_filter P hT) fun x hx _ =>
          (prod_pos fun i _ => hprod x (mem_filter.mp hx).1 i).le
      _ ≤ _ := force_pattern S I y
  have hcard : (T.filter P).card * 2 ^ (m + 1) ≤ S.card := by exact_mod_cast hmass
  rw [pow_succ, ← mul_assoc] at hcard
  change (T.filter P).card * 2 ^ m ≤ T.card
  omega

private lemma small_batch {d : ℕ} (g : Fin a → Fin 300 × Fin d) :
    ∃ b : Fin 300, 300 * (univ.filter fun i => (g i).1 = b).card ≤ a := by
  have h : ∑ b : Fin 300, 300 * (univ.filter fun i => (g i).1 = b).card ≤
      ∑ _b : Fin 300, a := by
    rw [← mul_sum, sum_card_fiberwise_eq_card_filter univ univ (fun i => (g i).1)]
    simp
  obtain ⟨b, _, hb⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨b, hb⟩

private lemma sampled_fibers {β : Type} [Fintype β] [DecidableEq β] [Nonempty β]
    (S : Finset (V a)) (hS : S.card = 2 ^ k) (hk : 0 < k) (ha : k ≤ a)
    (hcap : 16 * (Fintype.card β : ℝ) ^ 2 * Real.log (8 * a) ≤ k * Real.log 2)
    (m : ℕ) (hm : 2 * Fintype.card β * (m + 1) ≤ k) :
    ∃ (T : Finset (V a)) (g : Fin a → β), T ⊆ S ∧ 2 ^ (k - 1) ≤ T.card ∧
      ∀ b : β, ∀ y : V a,
        (T.filter fun x => ∀ i ∈ univ.filter (fun j => g j = b), x i = y i).card * 2 ^ m ≤
          T.card := by
  obtain ⟨U, hUS, hu, hr⟩ := bounded_words S (hk.trans_le ha)
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let w (x : V a) (i : Fin a) := Real.log (ratio S x i)
  have hsmall (x : V a) (hx : x ∈ U) (i : Fin a) :
      16 * (Fintype.card β : ℝ) ^ 2 * w x i ≤ k * Real.log 2 := by
    have hpos := lt_of_lt_of_le zero_lt_one (one_le_ratio (hUS hx) i)
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log hpos (hr x hx i))
      (by positivity)).trans hcap
  obtain ⟨T, g, hTU, ht, hbal⟩ := balance_weights (β := β) U w
    (show 0 < (k : ℝ) * Real.log 2 by positivity)
    (fun _ hx => sum_log_ratio hS (hUS hx))
    (fun _ hx i => Real.log_nonneg (one_le_ratio (hUS hx) i)) hsmall
  have hTS := hTU.trans hUS
  have hsize : S.card ≤ 2 * T.card := by omega
  refine ⟨T, g, hTS, ?_, fun b => pattern_count hTS hsize _ m ?_⟩
  · rw [hS, ← Nat.sub_add_cancel hk, pow_succ, mul_comm] at hsize
    exact Nat.le_of_mul_le_mul_left hsize (by decide)
  intro x hx
  have hm' : 2 * (Fintype.card β : ℝ) * (m + 1) ≤ k := by exact_mod_cast hm
  have hq : 0 < (Fintype.card β : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (mul_le_mul_iff_right₀ (show 0 < 2 * (Fintype.card β : ℝ) by positivity)).mp
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hm' htwo.le).trans (hbal x hx b)

end Groups

/-- For fixed `d ≥ 2` and large `k`, at least half the words have a common set
of `d - 2` disjoint coordinate groups. Together the groups use at most `a / 300`
coordinates. Each projection of the retained uniform set has at least `k / (1200 * d)`
bits of min-entropy, with integer division. -/
theorem group_sampling (d : ℕ) (hd : 2 ≤ d) : GroupSampling d := by
  have hdpos : 0 < d := by omega
  let : NeZero d := ⟨hdpos.ne'⟩
  let q := Fintype.card (Fin 300 × Fin d)
  have hq : 0 < q := Fintype.card_pos
  have hqeq : q = 300 * d := by simp [q]
  obtain ⟨K, hK⟩ := log_bound hdpos (show 0 < 16 * (q : ℝ) ^ 2 by positivity)
  refine ⟨max K (4 * q), 4 * q, by omega, by omega, by omega, ?_⟩
  intro a k hk ha had S hS
  have hk' : 4 * q ≤ k := (le_max_right _ _).trans hk
  have hkpos : 0 < k := by omega
  have hcap : 16 * (q : ℝ) ^ 2 * Real.log (8 * a) ≤ k * Real.log 2 := by
    have ha' : 0 < a := hkpos.trans_le ha
    have hpow : (a : ℝ) ≤ (k : ℝ) ^ d := by exact_mod_cast had
    apply le_trans _ (hK k ((le_max_left _ _).trans hk) hkpos)
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left hpow (by norm_num))) (by positivity)
  have hm : 2 * q * (k / (4 * q) + 1) ≤ k := by
    linarith only [Nat.div_mul_le_self k (4 * q), hk']
  obtain ⟨T, g, hT, ht, hf⟩ := sampled_fibers (β := Fin 300 × Fin d)
    S hS hkpos ha hcap (k / (4 * q)) hm
  obtain ⟨b, hb⟩ := small_batch g
  let c (j : Fin (d - 2)) := (b, j.castLE (Nat.sub_le d 2))
  let G (j : Fin (d - 2)) := univ.filter fun i => g i = c j
  refine ⟨T, G, hT, ht, ?_, ?_, fun j => hf (c j)⟩
  · intro i j hij
    refine disjoint_left.mpr fun p hp hp' => hij ?_
    have he : c i = c j := (mem_filter.mp hp).2.symm.trans (mem_filter.mp hp').2
    exact Fin.ext (congrArg (fun z : Fin 300 × Fin d => z.2.val) he)
  · apply le_trans _ hb
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro i hi
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hi
    exact mem_filter.mpr ⟨mem_univ _, congrArg Prod.fst (mem_filter.mp hj).2⟩

end PolynomialSums
