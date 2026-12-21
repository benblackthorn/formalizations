module

public import PEMultiPickOrdered

public section
noncomputable section

/-! # Long samples and repeated columns are unlikely -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Amplify

variable {I J : Type} [Fintype I] [Fintype J] {μ : ℝ} {a : ℕ}

theorem long_sample (hμ : 0 ≤ μ) (hm : μ ≤ 1) (hmean : Fintype.card J * μ ≤ a) :
    prob (pathWeight (ι := J) μ) (fun U => ¬ U.card ≤ 20*a) ≤ 1/2^(18*a) := by
  have exp : (1+μ)^Fintype.card J ≤ (2:ℝ)^(2*a) := by
    have h : 1+μ ≤ Real.exp μ := (add_comm ..).trans_le (Real.add_one_le_exp _)
    refine (pow_le_pow_left₀ (by positivity) h _).trans ?_
    rw [← Real.exp_natCast_mul,← Real.le_log_iff_exp_le (by positivity),Real.log_pow]
    have le := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg a)
    push_cast
    linarith only [hmean,le,Nat.cast_nonneg (α := ℝ) a]
  have sum : ∑ U : Finset J, pathWeight μ U * (2:ℝ)^U.card =
      (1+μ)^Fintype.card J := by
    have h := Fintype.prod_add (fun _ : J => μ * 2) (fun _ => 1-μ)
    have he : μ * 2 + (1-μ) = 1+μ := by ring
    simp only [he,prod_const,card_univ,card_compl,mul_pow] at h
    rw [h]
    refine sum_congr rfl fun U _ => ?_
    unfold pathWeight
    ac_rfl
  have bound : prob (pathWeight (ι := J) μ) (fun U => ¬ U.card ≤ 20*a) * 2^(20*a) ≤
      (2:ℝ)^(2*a) := by
    unfold prob
    rw [sum_mul]
    refine le_trans ?_ (sum.trans_le exp)
    refine sum_le_sum fun U _ => ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (coin_nonneg hμ hm U)
    split
    · next h =>
        rw [one_mul]
        exact pow_le_pow_right₀ one_le_two (le_of_not_ge h)
    rw [zero_mul]
    positivity
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^(2*a))
  rw [one_mul,mul_assoc,← pow_add,show 18*a+2*a = 20*a by omega]
  exact bound

variable [LinearOrder J] [LinearOrder I]

theorem coin_at (μ : ℝ) (j : J) : prob (pathWeight μ) (fun U => j ∈ U) = μ := by
  have h := coin_before μ j (fun _ => 1)
  simpa only [prob,mul_ite,mul_zero,mul_one,coin_mass] using h

theorem overlap_prob (hμ : 0 ≤ μ) (hm : μ ≤ 1) (i i' : I) (hne : i ≠ i')
    (j : J) :
    prob (tensor (pathWeight μ)) (fun ω => j ∈ ω i ∧ j ∈ ω i') ≤ μ^2 := by
  have h := coin_source J hμ hm
  let E (r : I) (ω : I → Finset J) := j ∈ ω r
  have bound := ordered_product h hμ E (by
    intro u v huv ω a
    simp [E,Function.update_of_ne huv.ne]) (by
    intro u ω
    simpa only [E,Function.update_self] using (coin_at μ j).le) {i,i'}
  simpa only [E,forall_mem_insert,mem_singleton,forall_eq,card_pair hne] using bound

end PolylogExtractors.Mosaic.Joint

end

/-! ## Samples with short rows and no common column -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Amplify

variable {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
  {μ : ℝ} {n a : ℕ}

@[expose] def nice (S : Finset I) (a : ℕ) (ω : I → Finset J) :=
  (∀ i ∈ S, (ω i).card ≤ 20*a) ∧ ∀ i ∈ S, ∀ k ∈ S, ∀ j ∈ ω i, j ∈ ω k → i = k

theorem nice_bound (hμ : 0 ≤ μ) (hm : μ ≤ 1) (hmean : Fintype.card J * μ ≤ a)
    (S : Finset I) :
    prob (tensor (pathWeight μ)) (fun ω : I → Finset J => ¬ nice S a ω) ≤
      S.card * (1/(2:ℝ)^(18*a)) + S.card * (S.card * (Fintype.card J * μ^2)) := by
  let law := tensor_source I (coin_source J hμ hm)
  let big (i : I) (ω : I → Finset J) := ¬ (ω i).card ≤ 20*a
  let bad (i k : I) (j : J) (ω : I → Finset J) := i ≠ k ∧ j ∈ ω i ∧ j ∈ ω k
  have hl (i : I) : prob (tensor (pathWeight μ)) (big i) ≤ 1/(2:ℝ)^(18*a) :=
    (local_prob (coin_source J hμ hm) i (fun U => ¬ U.card ≤ 20*a)).trans_le
      (long_sample hμ hm hmean)
  have hb (i k : I) (j : J) : prob (tensor (pathWeight μ)) (bad i k j) ≤ μ^2 := by
    by_cases h : i = k
    · simp [prob,bad,h,sq_nonneg]
    exact (prob_mono law (fun _ e => e.2)).trans (overlap_prob hμ hm i k h j)
  have L := prob_family law S big (fun i _ => hl i)
  have R := prob_family law S (fun i ω => ∃ k ∈ S, ∃ j ∈ univ, bad i k j ω)
    (fun i _ => prob_family law S (fun k ω => ∃ j ∈ univ, bad i k j ω)
      (fun k _ => prob_family law univ (bad i k) (fun j _ => hb i k j)))
  rw [card_univ] at R
  refine (prob_mono law ?_).trans ((prob_union law _ _).trans (add_le_add L R))
  intro ω h
  by_contra! hn
  refine h ⟨fun i hi => le_of_not_gt (fun e => hn.1 i hi (not_le_of_gt e)),?_⟩
  intro i hi k hk j hj hj'
  exact Classical.byContradiction fun ne => hn.2 i hi k hk j (mem_univ _) ⟨ne,hj,hj'⟩

end PolylogExtractors.Mosaic.Joint

end

/-! ## Size margins in the sampling bound -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Amplify

variable {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
  {μ : ℝ} {n a : ℕ}

theorem sample_margins (hk : IndexRange n a) {r : ℕ} (hs : r ≤ n^8)
    (hμ : 0 ≤ μ) (hmean : (2:ℝ)^a * μ ≤ a) :
    r * (1/(2:ℝ)^(18*a)) + r * (r * ((2:ℝ)^a * μ^2)) ≤ 1/4 := by
  have large := hk.large
  have nz : 0 < n := by omega
  have size : 8*r ≤ 2^(18*a) := by
    refine le_trans (Nat.mul_le_mul (by omega : 8 ≤ n) hs) ?_
    rw [← pow_succ']
    exact (hk.reserve_le (by decide)).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have rbound : 8*r*r*(a*a) ≤ 2^a := by
    refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 8 ≤ n)
      hs) hs) (Nat.mul_le_mul hk.small hk.small)) ?_
    rw [← pow_succ',← pow_add,← sq,← pow_add]
    exact hk.reserve_le (by decide)
  have s₁ : (r:ℝ) * (1/(2:ℝ)^(18*a)) ≤ 1/8 := by
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
    exact_mod_cast size
  have s₂ : (r:ℝ) * (r * ((2:ℝ)^a * μ^2)) ≤ 1/8 := by
    rw [le_div_iff₀ (by norm_num)]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^a)
    rw [mul_one]
    calc
      _ = 8 * r * r * (((2:ℝ)^a*μ) * (2^a*μ)) := by ring
      _ ≤ 8 * (r:ℝ) * r * (a*a) := mul_le_mul_of_nonneg_left
        (mul_le_mul hmean hmean (by positivity) (Nat.cast_nonneg a)) (by positivity)
      _ ≤ _ := by exact_mod_cast rbound
  exact (add_le_add s₁ s₂).trans (by norm_num)

theorem likely (hk : IndexRange n a) (hμ : 0 ≤ μ) (hm : μ ≤ 1)
    (hj : Fintype.card J = 2^a) (hmean : (2:ℝ)^a * μ ≤ a)
    {S : Finset I} (hs : S.card ≤ n^8) :
    prob (tensor (pathWeight μ)) (fun ω : I → Finset J => ¬ nice S a ω) ≤ 1/4 := by
  have eq : (Fintype.card J : ℝ) = 2^a := by exact_mod_cast hj
  have h := nice_bound hμ hm (by rw [eq]; exact hmean : (Fintype.card J : ℝ) * μ ≤ a) S
  rw [eq] at h
  exact h.trans (sample_margins hk hs hμ hmean)

end PolylogExtractors.Mosaic.Joint

end

/-! ## Lower bound for the comparison polynomial on a sample with no hits -/

section

namespace PolylogExtractors.Amplify

open Classical Finset

variable {ι X : Type} [LinearOrder ι] {test : X → Finset ι → ι → Prop} {x : X}
    {s t : ℕ} {B μ : ℝ} {z : ι → X → ℝ}

private theorem before_eq_of_card (S : Finset ι) {i j : ι}
    (h : (before S i).card = (before S j).card) : before S i = before S j := by
  have mono : Monotone (before S) := fun _ _ hij =>
    monotone_filter_right S fun _ _ hk => lt_of_lt_of_le hk hij
  rcases le_total i j with hij | hji
  · exact eq_of_subset_of_card_le (mono hij) h.ge
  · exact (eq_of_subset_of_card_le (mono hji) h.le).symm

/-- Either the path counts toward the score, its size exceeds the cutoff, or
one of its first `t` selected sites fails the test. -/
private theorem coin_cover (test : X → Finset ι → ι → Prop) (x : X) (ht : 0 < t)
    (S : Finset ι) :
    1 ≤ (if S.card ≤ t ∧ traceOK test x S then (1 : ℝ) else 0) + S.card / (t : ℝ) +
      ((S.filter fun i => (before S i).card < t ∧ ¬ test x (before S i) i).card : ℝ) := by
  split
  · exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  · rename_i h
    rw [zero_add]
    by_cases hs : S.card ≤ t
    · have hf : ¬ traceOK test x S := fun hg => h ⟨hs, hg⟩
      unfold traceOK at hf
      push Not at hf
      obtain ⟨i, hi, hb⟩ := hf
      have hp : before S i ⊂ S := by
        apply (ssubset_iff_of_subset (filter_subset _ S)).mpr
        exact ⟨i, hi, by simp⟩
      refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      rw [Nat.one_le_cast]
      exact card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, (card_lt_card hp).trans_le hs, hb⟩⟩
    · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
      exact (one_le_div (by exact_mod_cast ht)).mpr (Nat.cast_le.mpr (le_of_not_ge hs))

variable [Fintype ι]

/-- Group candidate sites by the number of selected predecessors. At any
one position all candidates have the same prefix, even across skipped sites. -/
private theorem coin_candidates
    (hbad : ∀ T : Finset ι, T.card < t → ((univ.filter fun i => ¬ test x T i).card : ℝ) ≤ B)
    (S : Finset ι) :
    ((univ.filter fun i => (before S i).card < t ∧ ¬ test x (before S i) i).card : ℝ) ≤ t * B := by
  let A := univ.filter fun i => (before S i).card < t ∧ ¬ test x (before S i) i
  have hr : Set.MapsTo (fun i => (before S i).card) (A : Set ι) (range t) :=
    fun _ hi => mem_range.mpr (mem_filter.mp hi).2.1
  rw [card_eq_sum_card_fiberwise hr, Nat.cast_sum]
  refine (sum_le_sum (g := fun _ => B) ?_).trans (by simp)
  intro n hn
  have hnt := mem_range.mp hn
  have rep : ∃ T : Finset ι, T.card < t ∧ ∀ i, (before S i).card = n → before S i = T := by
    by_cases hex : ∃ j, (before S j).card = n
    · obtain ⟨j, hj⟩ := hex
      exact ⟨before S j, hj.trans_lt hnt, fun _ hi => before_eq_of_card S (hi.trans hj.symm)⟩
    · exact ⟨∅, by simp only [card_empty]; omega, fun i hi => (hex ⟨i, hi⟩).elim⟩
  obtain ⟨T, hT, he⟩ := rep
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hbad T hT)
  intro i hi
  obtain ⟨hA, hn'⟩ := mem_filter.mp hi
  have hb := (mem_filter.mp hA).2.2
  rw [he i hn'] at hb
  exact mem_filter.mpr ⟨mem_univ _, hb⟩

/-- Expected number of failed tests among the first `t` selected sites. -/
theorem coin_bad_steps (hμ : 0 ≤ μ) (h1 : μ ≤ 1)
    (hbad : ∀ T : Finset ι, T.card < t → ((univ.filter fun i => ¬ test x T i).card : ℝ) ≤ B) :
    (∑ S : Finset ι, pathWeight μ S *
      ((S.filter fun i => (before S i).card < t ∧ ¬ test x (before S i) i).card : ℝ)) ≤
      t * B * μ := by
  simp only [natCast_card_filter]
  rw [coin_sum μ (fun T i => if T.card < t ∧ ¬ test x T i then 1 else 0)]
  simp only [sum_boole]
  calc
    _ ≤ μ * ∑ S : Finset ι, pathWeight μ S * (t * B) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun S _ =>
        mul_le_mul_of_nonneg_left (coin_candidates hbad S) (coin_nonneg hμ h1 S)) hμ
    _ = _ := by rw [← sum_mul, coin_mass, one_mul, mul_comm]

/-- The two losses are the Markov bound for long paths and the union bound
over positions for failed tests. -/
theorem coin_score_bound (ht : 0 < t) (hμ : 0 ≤ μ) (h1 : μ < 1)
    (hbad : ∀ T : Finset ι, T.card < t → ((univ.filter fun i => ¬ test x T i).card : ℝ) ≤ B)
    (hz : ∀ i, z i x = μ / (1 - μ)) :
    1 ≤ score (traceOK test) z t μ x + μ * Fintype.card ι / (t : ℝ) + t * B * μ := by
  have h := sum_le_sum (s := (univ : Finset (Finset ι))) fun S _ =>
    mul_le_mul_of_nonneg_left (coin_cover test x ht S) (coin_nonneg hμ h1.le S)
  simp only [mul_one, mul_add, ← mul_div_assoc, sum_add_distrib, ← sum_div,
    coin_mass, coin_mean_size] at h
  rw [score_eq_path_mass h1 hz]
  exact h.trans (add_le_add le_rfl (coin_bad_steps hμ h1.le hbad))

/-- One-sided comparison at a good sample with no hits. -/
theorem score_lower_no_hits (hs : 1 ≤ s) (hμ : 0 < μ) (h1 : μ < 1)
    (hmean : μ * Fintype.card ι ≤ s)
    (hbad : ∀ T : Finset ι, T.card < 10 * s → ((univ.filter fun i => ¬ test x T i).card : ℝ) ≤ B)
    (hcost : (10 * s : ℝ) * B * μ ≤ 1 / 4) (hz : ∀ i, z i x = μ / (1 - μ)) :
    1 / 2 ≤ score (traceOK test) z (10 * s) μ x := by
  have ht : 0 < 10 * s := by omega
  have hm : μ * Fintype.card ι / ((10 * s : ℕ) : ℝ) ≤ 1 / 10 := by
    rw [div_le_iff₀ (by exact_mod_cast ht)]
    push_cast
    linarith only [hmean]
  have hb : ((10 * s : ℕ) : ℝ) * B * μ ≤ 1 / 4 := by simpa using hcost
  have h := (coin_score_bound ht hμ.le h1 hbad hz).trans (add_le_add (add_le_add le_rfl hm) hb)
  linarith only [h]

end PolylogExtractors.Amplify

end

/-! ## Charge only failures at prefixes with a short next-column list -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Amplify

variable {J : Type} [LinearOrder J] [Fintype J] {μ : ℝ}

@[expose] def failed (P : Finset J → J → Prop) (U : Finset J) :=
  ∃ j ∈ U, ¬ P (before U j) j

@[expose] def poor (B : ℕ) (P : Finset J → J → Prop) (U : Finset J) :=
  ∃ j ∈ U, B < (univ.filter fun k => ¬ P (before U j) k).card

@[expose] def normalFail (B t : ℕ) (P : Finset J → J → Prop) (U : Finset J) :=
  U.card ≤ t ∧ failed P U ∧ ¬ poor B P U

private def clipped (B : ℕ) (P : Finset J → J → Prop) (T : Finset J) (j : J) :=
  P T j ∨ B < (univ.filter fun k => ¬ P T k).card

theorem normal_fail_bound (hμ : 0 ≤ μ) (hm : μ ≤ 1)
    (B t : ℕ) (P : Finset J → J → Prop) :
    prob (pathWeight μ) (normalFail B t P) ≤ (t:ℝ) * B * μ := by
  have few (T : Finset J) (_ : T.card < t) :
      ((univ.filter fun j => ¬ clipped B P T j).card : ℝ) ≤ B := by
    by_cases h : B < (univ.filter fun k => ¬ P T k).card
    · simp [clipped,h]
    simpa only [clipped,h,or_false] using (Nat.cast_le.mpr (le_of_not_gt h) :
      ((univ.filter fun k => ¬ P T k).card : ℝ) ≤ B)
  refine le_trans ?_ (coin_bad_steps (test := clipped B) (x := P) (B := (B:ℝ)) hμ hm few)
  refine sum_le_sum fun U _ => mul_le_mul_of_nonneg_left ?_ (coin_nonneg hμ hm U)
  split
  · next h =>
      obtain ⟨short,⟨j,hj,bad⟩,good⟩ := h
      have less : before U j ⊂ U :=
        (ssubset_iff_of_subset (filter_subset _ U)).mpr ⟨j,hj,by simp⟩
      rw [Nat.one_le_cast]
      exact card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,(card_lt_card less).trans_le short,
        fun e => good ⟨j,hj,(show P _ _ ∨ _ from e).resolve_left bad⟩⟩⟩
  exact Nat.cast_nonneg _

theorem missed_bound (hμ : 0 ≤ μ) (hm : μ ≤ 1)
    (B t : ℕ) (P Q : Finset J → J → Prop) :
    prob (pathWeight μ) (fun U => (U.card ≤ t ∧ (failed P U ∨ failed Q U)) ∧
      ¬ poor B P U ∧ ¬ poor B Q U) ≤ 2*(t:ℝ)*B*μ := by
  have law := coin_source J hμ hm
  have h := (prob_union law (normalFail B t P) (normalFail B t Q)).trans
    (add_le_add (normal_fail_bound hμ hm B t P) (normal_fail_bound hμ hm B t Q))
  refine le_trans (prob_mono law ?_) (h.trans_eq (by ring))
  rintro U ⟨⟨hs,hp|hq⟩,hl,hr⟩
  · exact Or.inl ⟨hs,hp,hl⟩
  exact Or.inr ⟨hs,hq,hr⟩

end PolylogExtractors.Mosaic.Joint

end

/-! ## Encoding a sequence of deletions by one number per position -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {I : Type} [DecidableEq I]

@[expose] def active (S : Finset I) (t : I → ℕ) (i : I) :=
  S.filter fun j => t j ≤ t i

/-- Positive numbers give the number of positions remaining immediately
before the deletion. Zero denotes a retained position. -/
theorem deletion (bad : Finset I → I → Prop) (S : Finset I) :
    ∃ t : I → ℕ, (∀ i, t i ≤ S.card) ∧
      (∀ i ∈ S, 0 < t i → bad (active S t i) i) ∧
      (∀ i ∈ S.filter (fun j => t j = 0), ¬ bad (S.filter (fun j => t j = 0)) i) := by
  induction S using Finset.strongInductionOn
  next S ih =>
    by_cases e : ∃ i ∈ S, bad S i
    · obtain ⟨i,hi,hb⟩ := e
      have lt := card_erase_lt_of_mem hi
      obtain ⟨t,ht,deleted,kept⟩ := ih (S.erase i) (erase_ssubset hi)
      let t' (j : I) := if j = i then S.card else t j
      have le (j : I) : t' j ≤ S.card := by
        unfold t'
        split
        · exact le_rfl
        exact (ht j).trans lt.le
      refine ⟨t',le,?_,?_⟩
      · intro j hj hp
        by_cases eq : j = i
        · subst j
          have all : active S t' i = S := filter_true_of_mem fun k _ => by
            simpa only [show t' i = S.card from ite_eq_left rfl] using le k
          rw [all]
          exact hb
        have he : t' j = t j := ite_eq_right eq
        have same : active S t' j = active (S.erase i) t j := by
          ext k
          rw [active,active,mem_filter,mem_filter,mem_erase,he]
          by_cases h : k = i
          · subst k
            have late := (ht j).trans_lt lt
            simp [t',late.not_ge]
          simp [show t' k = t k from ite_eq_right h,h]
        rw [same]
        exact deleted j (mem_erase.mpr ⟨eq,hj⟩) (he ▸ hp)
      have same : S.filter (fun j => t' j = 0) =
          (S.erase i).filter (fun j => t j = 0) := by
        ext j
        rw [mem_filter,mem_filter,mem_erase]
        by_cases h : j = i
        · subst j
          have pos := card_pos.mpr (show S.Nonempty from ⟨i,hi⟩)
          simp [t',pos.ne']
        simp [t',h]
      rw [same]
      exact kept
    refine ⟨fun _ => 0,fun _ => Nat.zero_le _,fun _ _ h => False.elim (Nat.lt_irrefl 0 h),?_⟩
    simp only [filter_true]
    exact fun i hi h => e ⟨i,hi,h⟩

end PolylogExtractors.Mosaic.Joint

end
