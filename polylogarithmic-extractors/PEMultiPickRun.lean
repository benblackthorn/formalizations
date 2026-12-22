module

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Logic.Equiv.Prod
public import PEParityMarkWalsh

public section
noncomputable section

/-! # The per-step charge and the union over schedules -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {n a r m : ℕ} {μ : ℝ}

theorem scan_cost (hk : IndexRange n a) (hmean : (2:ℝ)^a * μ ≤ a) :
    2 * ((20*a:ℕ):ℝ) * ((2*exceptions a:ℕ):ℝ) * μ ≤ 1/2^lostBits a := by
  have le : 80*a*a ≤ n^20 := by
    have hn := hk.large
    refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 80 ≤ n) hk.small) hk.small) ?_
    rw [← sq,← pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  refine le_trans (le_of_eq ?_) (hk.charge le hmean)
  push_cast
  ring

theorem schedule_cost (hk : IndexRange n a) (hr : r ≤ n^8)
    (hg : 2 + (10*scale n)*r ≤ lostBits a*m) :
    (((r+1 : ℕ)^r : ℕ) : ℝ) * (2^r * (1/(2:ℝ)^lostBits a)^m) ≤ 1/4 := by
  have hl := hk.large
  have hn : n ≤ 2^scale n := by
    unfold scale
    exact le_trans (Nat.le_mul_of_pos_left n (by decide : 0 < 2))
      ((Nat.le_pow_clog (by decide : 1 < 2) (2*n)).trans (Nat.pow_le_pow_right
        (by decide) (by omega)))
  have us : (r+1)*2 ≤ 2^(10*scale n) := by
    rw [mul_comm 10,pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left hn 10)
    have h : r+1 ≤ n^9 :=
      le_trans (Nat.succ_le_succ hr) (Nat.pow_lt_pow_right (by omega) (by decide))
    rw [show (10:ℕ) = 9+1 from rfl,pow_succ]
    exact Nat.mul_le_mul h (by omega)
  have eq : (4:ℝ)*(((r+1 : ℕ)^r : ℕ):ℝ)*2^r ≤ ((2:ℝ)^lostBits a) ^ m := by
    rw [← pow_mul,show (4:ℝ) = 2^2 by norm_num, mul_assoc]
    refine le_trans ?_ (pow_le_pow_right₀ one_le_two hg)
    rw [pow_add,pow_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Nat.cast_pow,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast us) _
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,← mul_div_assoc,div_le_div_iff₀
    (by positivity) (by norm_num),one_mul,mul_comm _ (4:ℝ),← mul_assoc]
  exact eq

end PolylogExtractors.Mosaic.Joint

end

/-! ## Weighted event bounds used in the deletion argument -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {X I : Type} [Fintype X] {p : X → ℝ} {D E : X → Prop}

/-- Mass of event `D` obtained by summing its indicator against `p`. -/
@[expose] def prob (p : X → ℝ) (D : X → Prop) :=
  ∑ x, p x * (if D x then 1 else 0)

theorem prob_mono (hp : Source p 0) (h : ∀ x, D x → E x) : prob p D ≤ prob p E := by
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hp.1 x)
  by_cases e : D x
  · rw [ite_eq_left e,ite_eq_left (h x e)]
  rw [ite_eq_right e]
  exact ite_nonneg zero_le_one le_rfl

theorem prob_union (hp : Source p 0) (D E : X → Prop) :
    prob p (fun x => D x ∨ E x) ≤ prob p D + prob p E := by
  unfold prob
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hp.1 x)
  by_cases d : D x <;> by_cases e : E x <;> simp [d,e]

theorem prob_family (hp : Source p 0) (s : Finset I) (E : I → X → Prop)
    {b : ℝ} (hb : ∀ i ∈ s, prob p (E i) ≤ b) :
    prob p (fun x => ∃ i ∈ s, E i x) ≤ s.card * b := by
  have bound : ∑ i ∈ s, prob p (E i) ≤ s.card * b :=
    (sum_le_sum hb).trans_eq (by rw [sum_const,nsmul_eq_mul])
  refine le_trans ?_ bound
  unfold prob
  rw [sum_comm (s := s)]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hp.1 x)
  have nn (i : I) (_ : i ∈ s) : (0:ℝ) ≤ (if E i x then 1 else 0) :=
    ite_nonneg zero_le_one le_rfl
  split
  · next h =>
      obtain ⟨i,hi,e⟩ := h
      exact le_trans (ite_eq_left e).symm.le (single_le_sum nn hi)
  exact sum_nonneg nn

theorem prob_compl (hp : Source p 0) (D : X → Prop) :
    prob p (fun x => ¬ D x) + prob p D = 1 := by
  unfold prob
  rw [← sum_add_distrib]
  refine Eq.trans (sum_congr rfl ?_) hp.2.1
  intro x _
  by_cases d : D x <;> simp [d]

end PolylogExtractors.Mosaic.Joint

end

/-! ## Resampling one coordinate in a finite product law -/

section

open Classical Finset Function

namespace PolylogExtractors.Mosaic.Joint

variable {I A : Type} [Fintype I] [Fintype A] {p : A → ℝ}

/-- Product weight of a tuple of independent samples from `p`. -/
@[expose] def tensor (p : A → ℝ) (ω : I → A) := ∏ i, p (ω i)

theorem tensor_source (I : Type) [Fintype I] [DecidableEq I] (hp : Source p 0) :
    Source (tensor (I := I) p) 0 := by
  refine ⟨fun ω => prod_nonneg fun _ _ => hp.1 _,?_,?_⟩
  · simpa only [tensor,hp.2.1,prod_const_one] using
      (Fintype.prod_sum (fun (_ : I) (a : A) => p a)).symm
  intro ω
  rw [pow_zero,div_one]
  exact prod_le_one₀ (fun _ _ => hp.1 _) (fun i _ => by simpa using hp.2.2 (ω i))

variable [DecidableEq I]

private def resampleAt (i : I) (t : (I → A) × A) := (update t.1 i t.2,t.1 i)

omit [Fintype I] [Fintype A] in
private theorem resample_inverse (i : I) : Involutive (resampleAt (A := A) i) := by
  rintro ⟨ω,a⟩
  simp [resampleAt]

omit [Fintype A] in
private theorem resample_mass (i : I) (ω : I → A) (a : A) :
    tensor p (update ω i a) * p (ω i) = tensor p ω * p a := by
  have eq : (∏ j ∈ univ.erase i, p (update ω i a j)) = ∏ j ∈ univ.erase i, p (ω j) :=
    prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
  unfold tensor
  rw [← mul_prod_erase univ (fun j => p (update ω i a j)) (mem_univ i),
    ← mul_prod_erase univ (fun j => p (ω j)) (mem_univ i),eq,update_self]
  ac_rfl

theorem resample (hp : Source p 0) (i : I) (T : (I → A) → ℝ) :
    (∑ ω, tensor p ω * T ω) =
      ∑ ω, tensor p ω * ∑ a, p a * T (update ω i a) := by
  let G (t : (I → A) × A) := tensor p t.1 * p t.2 * T t.1
  let e := Involutive.toPerm _ (resample_inverse (A := A) i)
  have he := Equiv.sum_comp e G
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  have eq (ω : I → A) (a : A) : G (e (ω,a)) =
      tensor p ω * (p a * T (update ω i a)) := by
    change tensor p (update ω i a) * p (ω i) * T (update ω i a) = _
    rw [resample_mass,mul_assoc]
  simp only [eq,← mul_sum] at he
  refine Eq.trans ?_ he.symm
  refine sum_congr rfl fun ω _ => ?_
  simp only [G]
  rw [← sum_mul,← mul_sum,hp.2.1,mul_one]

end PolylogExtractors.Mosaic.Joint

end

/-! ## Restriction of a product law to the retained coordinates -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {p : A → ℝ}

theorem restrict_tensor (hp : Source p 0) (S : Finset I) (D : (S → A) → Prop) :
    prob (tensor p) (fun ω : I → A => D (fun i => ω i.val)) = prob (tensor p) D := by
  let T := { i : I // i ∉ S }
  let e : (I → A) ≃ (S → A) × (T → A) :=
    Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => A)
  let G (z : (S → A) × (T → A)) := tensor p z.1 * tensor p z.2 * (if D z.1 then 1 else 0)
  have eq (ω : I → A) : tensor p ω * (if D (fun i => ω i.val) then 1 else 0) = G (e ω) := by
    unfold tensor
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ S)]
    change _ = (∏ i : S, p (ω i.val)) * (∏ i : T, p (ω i.val)) *
      (if D (fun i => ω i.val) then 1 else 0)
    congr 4
    exact Subsingleton.elim _ _
  unfold prob
  simp only [eq]
  rw [e.sum_comp G,Fintype.sum_prod_type]
  refine sum_congr rfl fun ω _ => ?_
  change (∑ x : T → A, tensor p ω * tensor p x * (if D ω then 1 else 0)) = _
  rw [← sum_mul,← mul_sum,(tensor_source T hp).2.1,mul_one]

end PolylogExtractors.Mosaic.Joint

end

/-! ## Independent site coins on ordered paths -/

section

namespace PolylogExtractors.Amplify

open Classical Finset

variable {ι X : Type} [Fintype ι] {μ : ℝ}

theorem coin_mass (ι : Type) [Fintype ι] (μ : ℝ) :
    ∑ S : Finset ι, pathWeight μ S = 1 := by
  have h := Fintype.prod_add (fun _ : ι => μ) (fun _ => 1 - μ)
  simpa [pathWeight, card_compl] using h.symm

theorem coin_nonneg (hμ : 0 ≤ μ) (h1 : μ ≤ 1) (S : Finset ι) :
    0 ≤ pathWeight μ S :=
  mul_nonneg (pow_nonneg hμ _) (pow_nonneg (sub_nonneg.mpr h1) _)

/-- On a sample with no hits the score is the mass of accepted short paths. -/
theorem score_eq_path_mass {z : ι → X → ℝ} {x : X} (h1 : μ < 1)
    (hz : ∀ i, z i x = μ / (1 - μ)) (good : X → Finset ι → Prop) (t : ℕ) :
    score good z t μ x = ∑ S : Finset ι, pathWeight μ S *
      (if S.card ≤ t ∧ good x S then 1 else 0) := by
  rw [score, sum_filter, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  by_cases h : S.card ≤ t ∧ good x S
  · rw [ite_eq_left h.1, term, ite_eq_left h.2, ite_eq_left h, mul_one]
    simp_rw [hz]
    have he : (1 - μ) ^ Fintype.card ι =
        (1 - μ) ^ (Fintype.card ι - S.card) * (1 - μ) ^ S.card := by
      rw [← pow_add, Nat.sub_add_cancel (card_le_univ S)]
    rw [prod_const, div_pow, pathWeight, he, mul_assoc,
      mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr h1.ne')), mul_comm]
  · rw [ite_eq_right h, mul_zero]
    by_cases hs : S.card ≤ t
    · rw [ite_eq_left hs, term, ite_eq_right (fun hg => h ⟨hs, hg⟩), mul_zero]
    · rw [ite_eq_right hs, mul_zero]

variable [LinearOrder ι]

/-- Pair the two outcomes at site `i`. Its coin cannot change its own prefix. -/
theorem coin_before (μ : ℝ) (i : ι) (f : Finset ι → ℝ) :
    (∑ S : Finset ι, if i ∈ S then pathWeight μ S * f (before S i) else 0) =
      μ * ∑ S : Finset ι, pathWeight μ S * f (before S i) := by
  have split : (univ : Finset (Finset ι)) = (insert i (univ.erase i)).powerset := by
    rw [insert_erase (mem_univ _), powerset_univ]
  rw [split, sum_powerset_insert (notMem_erase i univ),
    sum_powerset_insert (notMem_erase i univ), ← sum_add_distrib, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  have hi : i ∉ S := fun h => notMem_erase i univ (mem_powerset.mp hS h)
  have hc := card_le_univ (insert i S)
  rw [card_insert_of_notMem hi] at hc
  have he : Fintype.card ι - S.card = Fintype.card ι - (S.card + 1) + 1 := by omega
  have hb : before (insert i S) i = before S i := by simp [before, filter_insert]
  rw [ite_eq_right hi, ite_eq_left (mem_insert_self _ _), zero_add, hb]
  unfold pathWeight
  rw [card_insert_of_notMem hi, he, pow_succ μ, pow_succ (1 - μ)]
  ring

/-- Sum any function of a site and the earlier selected sites over the marked path. -/
theorem coin_sum (μ : ℝ) (f : Finset ι → ι → ℝ) :
    (∑ S : Finset ι, pathWeight μ S * ∑ i ∈ S, f (before S i) i) =
      μ * ∑ S : Finset ι, pathWeight μ S * ∑ i, f (before S i) i := by
  calc
    _ = ∑ S : Finset ι, ∑ i, if i ∈ S then pathWeight μ S * f (before S i) i else 0 := by
      simp only [sum_ite_mem_eq, mul_sum]
    _ = ∑ i, μ * ∑ S : Finset ι, pathWeight μ S * f (before S i) i := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => coin_before μ i (fun T => f T i)
    _ = _ := by
      rw [← mul_sum, sum_comm]
      simp only [mul_sum]

theorem coin_mean_size (ι : Type) [Fintype ι] [LinearOrder ι] (μ : ℝ) :
    (∑ S : Finset ι, pathWeight μ S * S.card) = μ * Fintype.card ι := by
  simpa only [sum_const, nsmul_eq_mul, mul_one, card_univ, ← sum_mul, coin_mass, one_mul]
    using coin_sum (ι := ι) μ (fun _ _ => 1)

end PolylogExtractors.Amplify

end

/-! ## Independent cell coins grouped by row -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Amplify

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {μ : ℝ}

theorem coin_source (J : Type) [Fintype J] (hμ : 0 ≤ μ) (hm : μ ≤ 1) :
    Source (pathWeight (ι := J) μ) 0 := by
  refine ⟨coin_nonneg hμ hm,coin_mass J μ,fun S => ?_⟩
  rw [pow_zero,div_one,← coin_mass J μ]
  exact single_le_sum (fun s _ => coin_nonneg hμ hm s) (mem_univ S)

/-- Combine row samples into one lexicographically ordered set of cells. -/
@[expose] def join (ω : I → Finset J) : Finset (Lex (I × J)) :=
  univ.filter fun v => (ofLex v).2 ∈ ω (ofLex v).1

/-- Extract the selected columns in row `i` from a set of cells. -/
@[expose] def strip (S : Finset (Lex (I × J))) (i : I) : Finset J :=
  univ.filter fun j => toLex (i,j) ∈ S

theorem strip_join (ω : I → Finset J) : strip (join ω) = ω := by
  ext i j
  simp [strip,join]

theorem join_strip (S : Finset (Lex (I × J))) : join (strip S) = S := by
  ext v
  simp [strip,join]

/-- Identify a family of row samples with its set of selected cells. -/
@[expose] def joinEquiv (I J : Type) [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] :
    (I → Finset J) ≃ Finset (Lex (I × J)) where
  toFun := join
  invFun := strip
  left_inv := strip_join
  right_inv := join_strip

theorem coin_factors (S : Finset J) :
    pathWeight μ S = ∏ j, (if j ∈ S then μ else 1-μ) := by
  rw [pathWeight,prod_ite,filter_mem_eq_inter,univ_inter,← sdiff_eq_filter,
    prod_const,prod_const,card_sdiff_of_subset (subset_univ _),card_univ]

theorem join_mass (ω : I → Finset J) :
    tensor (pathWeight μ) ω = pathWeight μ (join ω) := by
  rw [coin_factors,← toLex.prod_comp,Fintype.prod_prod_type]
  refine prod_congr rfl fun i _ => ?_
  rw [coin_factors]
  simp only [join,mem_filter,mem_univ,true_and,ofLex_toLex]

theorem join_prob (D : Finset (Lex (I × J)) → Prop) :
    prob (tensor (pathWeight μ)) (fun ω => D (join ω)) = prob (pathWeight μ) D := by
  unfold prob
  simp only [join_mass]
  exact (joinEquiv I J).sum_comp (fun S => pathWeight μ S * (if D S then 1 else 0))

end PolylogExtractors.Mosaic.Joint

end

/-! ## Revealing the samples in their original order -/

section

open Classical Finset Function

namespace PolylogExtractors.Mosaic.Joint

variable {I A : Type} [LinearOrder I] [Fintype I] [Fintype A] {p : A → ℝ}
  {δ : ℝ}

/-- The list to test at i is fixed in advance. It may include later
positions, but their samples do not participate in this test. -/
theorem ordered_product (hp : Source p 0) (hδ : 0 ≤ δ)
    (E : I → (I → A) → Prop)
    (past : ∀ i j, i < j → ∀ ω a, (E i (update ω j a) ↔ E i ω))
    (bound : ∀ i ω, prob p (fun a => E i (update ω i a)) ≤ δ)
    (S : Finset I) :
    prob (tensor p) (fun ω => ∀ i ∈ S, E i ω) ≤ δ^S.card := by
  have law := tensor_source I hp
  induction S using Finset.induction_on_max with
  | empty => simpa [prob] using law.2.1.le
  | insert i S hi ih =>
    have ne : i ∉ S := fun h => lt_irrefl i (hi i h)
    rw [card_insert_of_notMem ne,pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih hδ)
    unfold prob
    rw [resample hp i,sum_mul]
    refine sum_le_sum fun ω _ => ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (law.1 ω)
    have eq (a : A) : (∀ j ∈ insert i S, E j (update ω i a)) ↔
        E i (update ω i a) ∧ ∀ j ∈ S, E j ω := by
      rw [forall_mem_insert]
      exact and_congr_right fun _ => forall_congr' fun j =>
        forall_congr' fun hj => past j i (hi j hj) ω a
    by_cases h : ∀ j ∈ S, E j ω
    · simp only [eq,iff_true_intro h,and_true,↓reduceIte,one_mul]
      exact bound i ω
    simp only [eq,h,and_false,↓reduceIte,mul_zero,sum_const_zero,zero_mul,le_refl]

/-- A local test depending only on the one sampled coordinate. -/
theorem local_prob (hp : Source p 0) (i : I) (D : A → Prop) :
    prob (tensor p) (fun ω => D (ω i)) = prob p D := by
  unfold prob
  rw [resample hp i]
  simp only [update_self,← sum_mul]
  rw [show (∑ ω : I → A, tensor p ω) = 1 from (tensor_source I hp).2.1,one_mul]

end PolylogExtractors.Mosaic.Joint

end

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

/-- Selected rows sample disjoint column sets of size at most `20 * a` each. -/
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

/-- Some sampled column fails its test given the earlier sampled columns. -/
@[expose] def failed (P : Finset J → J → Prop) (U : Finset J) :=
  ∃ j ∈ U, ¬ P (before U j) j

/-- For some sampled column, its prefix makes more than `B` columns in the full row fail. -/
@[expose] def poor (B : ℕ) (P : Finset J → J → Prop) (U : Finset J) :=
  ∃ j ∈ U, B < (univ.filter fun k => ¬ P (before U j) k).card

/-- A sample of size ≤t fails with ≤B possible failures per tested prefix. -/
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

/-- Positions of `S` whose deletion labels do not exceed that of `i`. -/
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

/-! # A finite common set of schedules for the two sides -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {I : Type} [DecidableEq I]

/-- Deletion labels from zero to `S.card`, with zero marking retained positions. -/
abbrev Schedule (S : Finset I) := S → Fin (S.card+1)

/-- Extend a deletion schedule by assigning zero to positions outside `S`. -/
@[expose] def time (S : Finset I) (t : Schedule S) (i : I) :=
  if h : i ∈ S then (t ⟨i,h⟩).val else 0

/-- Rows still present when the schedule calls for testing `i`. -/
@[expose] def checkAt (S : Finset I) (t : Schedule S) (i : I) :=
  active S (time S t) i

/-- Positions assigned zero and hence retained by the deletion schedule. -/
@[expose] def survivors (S : Finset I) (t : Schedule S) := S.filter fun i => time S t i = 0

theorem schedule_card (S : Finset I) : Fintype.card (Schedule S) = (S.card+1)^S.card := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]

theorem checkAt_mem {S : Finset I} (t : Schedule S) {i : I} (hi : i ∈ S) :
    i ∈ checkAt S t i := mem_filter.mpr ⟨hi,le_rfl⟩

theorem checkAt_sub (S : Finset I) (t : Schedule S) (i : I) :
    checkAt S t i ⊆ S := filter_subset _ _

theorem schedule (bad : Finset I → I → Prop) (S : Finset I) :
    ∃ t : Schedule S,
      (∀ i ∈ S, i ∉ survivors S t → bad (checkAt S t i) i) ∧
      (∀ i ∈ survivors S t, ¬ bad (survivors S t) i) := by
  obtain ⟨d,hd,del,keep⟩ := deletion bad S
  let t : Schedule S := fun i => ⟨d i.val,Nat.lt_succ_of_le (hd i.val)⟩
  have eq (i : I) (hi : i ∈ S) : time S t i = d i := by simp only [time,hi,↓reduceDIte,t]
  have same : survivors S t = S.filter fun i => d i = 0 := by
    exact filter_congr fun i hi => by rw [eq _ hi]
  refine ⟨t,?_,by rwa [same]⟩
  intro i hi hn
  have h : checkAt S t i = active S d i :=
    filter_congr fun j hj => by rw [eq _ hj,eq _ hi]
  rw [h]
  exact del i hi (Nat.pos_of_ne_zero fun e => hn (mem_filter.mpr ⟨hi,(eq i hi).trans e⟩))

end PolylogExtractors.Mosaic.Joint

end

/-! ## Counting failed checks away from the two lists of poor labels -/

section

open Classical Finset Function

namespace PolylogExtractors.Mosaic.Joint

variable {I A : Type} [LinearOrder I] [Fintype I] [Fintype A] {p : A → ℝ}
  {δ : ℝ} {m : ℕ}

/-- Some deletion schedule makes `E` hold for at least `m` positions of `S`. -/
@[expose] def tooMany (S : Finset I) (m : ℕ) (E : Finset I → I → (I → A) → Prop)
    (ω : I → A) :=
  ∃ t : Schedule S, m ≤ (S.filter fun i => E (checkAt S t i) i ω).card

theorem marked_bound (hp : Source p 0) (hδ : 0 ≤ δ) (m : ℕ)
    (E : Finset I → I → (I → A) → Prop)
    (past : ∀ C, ∀ i ∈ C, ∀ j, i < j → ∀ ω a, (E C i (update ω j a) ↔ E C i ω))
    (bound : ∀ C, ∀ i ∈ C, ∀ ω, prob p (fun a => E C i (update ω i a)) ≤ δ)
    (S : Finset I) :
    prob (tensor p) (tooMany S m E) ≤
      (((S.card+1 : ℕ)^S.card : ℕ) : ℝ) * (2^S.card * δ^m) := by
  have law := tensor_source I hp
  let test (t : Schedule S) (i : I) (ω : I → A) := i ∈ S ∧ E (checkAt S t i) i ω
  have step (t : Schedule S) (U : Finset I) :
      prob (tensor p) (fun ω => ∀ i ∈ U, test t i ω) ≤ δ^U.card := by
    refine ordered_product hp hδ _ ?_ ?_ U
    · intro i j h ω a
      exact and_congr_right fun hi => past _ _ (checkAt_mem t hi) j h ω a
    intro i ω
    by_cases hi : i ∈ S
    · simp only [test,hi,true_and]
      exact bound _ _ (checkAt_mem t hi) ω
    simpa only [prob,test,hi,false_and,↓reduceIte,mul_zero,sum_const_zero] using hδ
  let event (t : Schedule S) (ω : I → A) :=
    ∃ U ∈ S.powersetCard m, ∀ i ∈ U, test t i ω
  have cost (t : Schedule S) : prob (tensor p) (event t) ≤ 2^S.card * δ^m := by
    have hc : (S.powersetCard m).card ≤ 2^S.card :=
      (card_le_card (show S.powersetCard m ⊆ S.powerset from fun U hU =>
        mem_powerset.mpr (mem_powersetCard.mp hU).1)).trans_eq (card_powerset S)
    refine (prob_family law _ (fun U ω => ∀ i ∈ U, test t i ω) (b := δ^m) ?_).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity))
    exact fun U hU => (step t U).trans_eq (by rw [(mem_powersetCard.mp hU).2])
  have use := prob_family law univ event (fun t _ => cost t)
  rw [card_univ,schedule_card] at use
  refine (prob_mono law ?_).trans use
  rintro ω ⟨t,ht⟩
  obtain ⟨U,hu,he⟩ := exists_subset_card_eq ht
  refine ⟨t,mem_univ _,U,mem_powersetCard.mpr ⟨hu.trans (filter_subset ..),he⟩,?_⟩
  exact fun i hi => mem_filter.mp (hu hi)

end PolylogExtractors.Mosaic.Joint

end

/-! ## Deterministic deletion on a sample with few marked failures -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {I A : Type} [LinearOrder I]

/-- Positions failing a row test with both labels outside their lists. -/
@[expose] def missed (bad poorLeft poorRight : Finset I → I → (I → A) → Prop)
    (C : Finset I) (i : I) (ω : I → A) :=
  bad C i ω ∧ ¬ poorLeft C i ω ∧ ¬ poorRight C i ω

/-- Subsets obtained by deleting at most `3 * m` positions from `S`. -/
@[expose] def largeParts (S : Finset I) (m : ℕ) :=
  S.powerset.filter fun U => S.card ≤ U.card + 3*m

theorem remove (S : Finset I) (m : ℕ) (bad poorLeft poorRight : Finset I → I → (I → A) → Prop)
    (ω : I → A) (left : ¬ tooMany S m poorLeft ω) (right : ¬ tooMany S m poorRight ω)
    (fails : ¬ tooMany S m (missed bad poorLeft poorRight) ω) :
    ∃ U ∈ largeParts S m, ∀ i ∈ U, ¬ bad U i ω := by
  obtain ⟨t,del,keep⟩ := schedule (fun C i => bad C i ω) S
  let D (E : Finset I → I → (I → A) → Prop) := S.filter fun i => E (checkAt S t i) i ω
  have hl : (D poorLeft).card < m := lt_of_not_ge fun h => left ⟨t,h⟩
  have hr : (D poorRight).card < m := lt_of_not_ge fun h => right ⟨t,h⟩
  let M := missed bad poorLeft poorRight
  have hm : (D M).card < m := lt_of_not_ge fun h => fails ⟨t,h⟩
  let U := survivors S t
  have cover : S ⊆ U ∪ (D poorLeft ∪ (D poorRight ∪ D M)) := by
    intro i hi
    by_cases h : i ∈ U
    · exact mem_union_left _ h
    refine mem_union_right _ ?_
    by_cases h₁ : poorLeft (checkAt S t i) i ω
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,h₁⟩)
    refine mem_union_right _ ?_
    by_cases h₂ : poorRight (checkAt S t i) i ω
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,h₂⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hi,del i hi h,h₁,h₂⟩)
  have h₁ := (card_le_card cover).trans (card_union_le _ _)
  have h₂ := card_union_le (D poorLeft) (D poorRight ∪ D M)
  have h₃ := card_union_le (D poorRight) (D M)
  exact ⟨U,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),by omega⟩,keep⟩

end PolylogExtractors.Mosaic.Joint

end

/-! ## A batch can be rescued by its large passing sublists -/

section

open Classical Finset Function

namespace PolylogExtractors.Mosaic.Joint

variable {I A X : Type} [LinearOrder I] [Fintype I] [Fintype A] [Fintype X]
  {p : A → ℝ} {δ : ℝ} {m : ℕ}

omit [LinearOrder I] [Fintype I] in
/-- The rescue sum charges only the retained set, even though several
different deletion sequences might have produced it. -/
theorem charge_sets (S : Finset I) (U : Finset (Finset I)) (sub : U ⊆ S.powerset)
    (q : X → ℝ) (hq : Source q 0) (G : Finset I → X → Prop) (W : Finset I → ℝ)
    (cost : ∀ J ∈ U, prob q (G J) ≤ W J)
    (cover : 1/2 ≤ prob q (fun x => ∃ J ∈ U, G J x)) :
    1/4 ≤ (2:ℝ)^S.card * ∑ J ∈ U, W J ^ 2 := by
  have large : 1/2 ≤ ∑ J ∈ U, W J := by
    refine cover.trans (le_trans ?_ (sum_le_sum cost))
    unfold prob
    rw [sum_comm (s := U)]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hq.1 x)
    have hn (J : Finset I) (_ : J ∈ U) : (0:ℝ) ≤ if G J x then 1 else 0 :=
      ite_nonneg zero_le_one le_rfl
    split
    · next h =>
        obtain ⟨J,hJ,hx⟩ := h
        exact le_trans (ite_eq_left hx).symm.le (single_le_sum hn hJ)
    exact sum_nonneg hn
  have cs : (∑ J ∈ U, W J)^2 ≤ U.card * ∑ J ∈ U, W J ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq U (fun _ => (1:ℝ)) W
  have card : U.card ≤ 2^S.card := (card_le_card sub).trans_eq (card_powerset S)
  rw [show (1:ℝ)/4 = (1/2)^2 by norm_num]
  exact (pow_le_pow_left₀ (by norm_num) large 2).trans (cs.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast card) (sum_nonneg fun _ _ => sq_nonneg _)))

theorem keep (hp : Source p 0) (hδ : 0 ≤ δ) (S : Finset I) (m : ℕ)
    (small : (((S.card+1 : ℕ)^S.card : ℕ) : ℝ) * (2^S.card * δ^m) ≤ 1/4)
    (bad poorLeft poorRight : Finset I → I → (I → A) → Prop)
    (nice : (I → A) → Prop)
    (likely : prob (tensor p) (fun ω => ¬ nice ω) ≤ 1/4)
    (left : ∀ ω, nice ω → ¬ tooMany S m poorLeft ω)
    (right : ∀ ω, nice ω → ¬ tooMany S m poorRight ω)
    (past : ∀ C, ∀ i ∈ C, ∀ j, i < j → ∀ ω a,
       (missed bad poorLeft poorRight C i (update ω j a) ↔ missed bad poorLeft poorRight C i ω))
    (bound : ∀ C, ∀ i ∈ C, ∀ ω, prob p (fun a =>
       missed bad poorLeft poorRight C i (update ω i a)) ≤ δ)
    (W : Finset I → ℝ) (charge : ∀ U ∈ largeParts S m,
      prob (tensor p) (fun ω => nice ω ∧ ∀ i ∈ U, ¬ bad U i ω) ≤ W U) :
    1/4 ≤ (2:ℝ)^S.card * ∑ U ∈ largeParts S m, W U ^ 2 := by
  have law := tensor_source I hp
  let lost := tooMany S m (missed bad poorLeft poorRight)
  have few : prob (tensor p) lost ≤ 1/4 :=
    (marked_bound hp hδ m _ past bound S).trans small
  let ok (U : Finset I) (ω : I → A) := nice ω ∧ ∀ i ∈ U, ¬ bad U i ω
  let done (ω : I → A) := ∃ U ∈ largeParts S m, ok U ω
  refine charge_sets S _ (filter_subset _ _) _ law ok W charge ?_
  have fail : prob (tensor p) (fun ω => ¬ done ω) ≤ 1/4+1/4 := by
    refine le_trans (prob_mono law ?_)
      ((prob_union law (fun ω => ¬ nice ω) lost).trans (add_le_add likely few))
    intro ω h
    by_contra! good
    obtain ⟨U,hU,pas⟩ := remove S m bad poorLeft poorRight ω
      (left _ good.1) (right _ good.1) good.2
    exact h ⟨U,hU,good.1,pas⟩
  change 1/2 ≤ prob (tensor p) done
  linarith only [fail,prob_compl law done]

end PolylogExtractors.Mosaic.Joint

end

/-! ## Two families of prefix tests with a common deletion schedule -/

section

open Classical Finset Function

namespace PolylogExtractors.Mosaic.Joint
open Amplify

variable {I J : Type} [LinearOrder I] [Fintype I] [LinearOrder J] [Fintype J]
  {μ δ : ℝ} {B t m : ℕ}

/-- Column test parametrized by active rows, current row, samples and local history. -/
abbrev Scan (I J : Type) := Finset I → I → (I → Finset J) → Finset J → J → Prop

/-- Changing samples in the current or later rows leaves the test unchanged. -/
@[expose] def readsPast (P : Scan I J) :=
  ∀ C i k, i ≤ k → ∀ ω U, P C i (update ω k U) = P C i ω

/-- At some sampled column in row `i`, the prefix yields more than `B` failures across all
columns. -/
@[expose] def sparse (P : Scan I J) (B : ℕ) (C : Finset I) (i : I) (ω : I → Finset J) :=
  poor B (P C i ω) (ω i)

/-- A row of sample size at most `t` fails either scan. -/
@[expose] def dropRow (P Q : Scan I J) (t : ℕ) (C : Finset I) (i : I)
    (ω : I → Finset J) :=
  (ω i).card ≤ t ∧ (failed (P C i ω) (ω i) ∨ failed (Q C i ω) (ω i))

/-- Either scan rejects the short sample but neither encounters too many failing columns. -/
@[expose] def regularDrop (P Q : Scan I J) (B t : ℕ) :=
  missed (dropRow P Q t) (sparse P B) (sparse Q B)

variable {P Q : Scan I J}

omit [Fintype I] in
theorem regular_past (hp : readsPast P) (hq : readsPast Q) (C : Finset I)
    {i j : I} (lt : i < j) (ω : I → Finset J) (U : Finset J) :
    regularDrop P Q B t C i (update ω j U) ↔ regularDrop P Q B t C i ω := by
  simp only [regularDrop,missed,dropRow,sparse,hp _ _ _ lt.le,hq _ _ _ lt.le,
    update_of_ne lt.ne]

omit [Fintype I] in
theorem regular_bound (hμ : 0 ≤ μ) (hm : μ ≤ 1) (hp : readsPast P) (hq : readsPast Q)
    (C : Finset I) (i : I) (ω : I → Finset J) :
    prob (pathWeight μ) (fun U => regularDrop P Q B t C i (update ω i U)) ≤ 2*(t:ℝ)*B*μ := by
  simp only [regularDrop,missed,dropRow,sparse,hp _ _ _ le_rfl,hq _ _ _ le_rfl,update_self]
  exact missed_bound hμ hm B t _ _

theorem scan_keep (hμ : 0 ≤ μ) (hm : μ ≤ 1) (hp : readsPast P) (hq : readsPast Q)
    (S : Finset I) (m : ℕ) (hδ : 0 ≤ δ) (le : 2*(t:ℝ)*B*μ ≤ δ)
    (small : (((S.card+1 : ℕ)^S.card : ℕ) : ℝ) * (2^S.card * δ^m) ≤ 1/4)
    (nice : (I → Finset J) → Prop)
    (likely : prob (tensor (pathWeight μ)) (fun ω => ¬ nice ω) ≤ 1/4)
    (left : ∀ ω, nice ω → ¬ tooMany S m (sparse P B) ω)
    (right : ∀ ω, nice ω → ¬ tooMany S m (sparse Q B) ω)
    (W : Finset I → ℝ) (charge : ∀ U ∈ largeParts S m,
      prob (tensor (pathWeight μ)) (fun ω => nice ω ∧ ∀ i ∈ U, ¬ dropRow P Q t U i ω) ≤ W U) :
    1/4 ≤ (2:ℝ)^S.card * ∑ U ∈ largeParts S m, W U ^ 2 :=
  keep (coin_source J hμ hm) hδ S m small _ _ _ nice likely left right
    (fun C _ _ _ lt => regular_past hp hq C lt)
    (fun C i _ ω => (regular_bound hμ hm hp hq C i ω).trans le) W charge

end PolylogExtractors.Mosaic.Joint

end

/-! ## A prefix within a sampled row -/

section

open Classical Finset Function

namespace PolylogExtractors.Mosaic.Joint
open Amplify

variable {I J : Type} [LinearOrder I] [LinearOrder J] [Fintype J]

/-- Samples from earlier active rows together with `T` in the current active row. -/
@[expose] def frame (C : Finset I) (i : I) (ω : I → Finset J) (T : Finset J) :=
  join (fun r : C => if r.val < i then ω r.val else if r.val = i then T else ∅)

theorem frame_past (C : Finset I) {i k : I} (le : i ≤ k) (ω : I → Finset J)
    (U T : Finset J) : frame C i (update ω k U) T = frame C i ω T := by
  unfold frame
  refine congrArg join (funext fun r => ?_)
  by_cases h : r.val < i
  · rw [update_of_ne (h.trans_le le).ne]
  simp only [h,↓reduceIte]

theorem frame_before (C : Finset I) (i : C) (ω : I → Finset J) (j : J) :
    frame C i.val ω (before (ω i.val) j) =
      before (join (fun k : C => ω k.val)) (toLex (i,j)) := by
  ext v
  obtain ⟨⟨k,t⟩,rfl⟩ := toLex.surjective v
  simp only [frame,join,before,mem_filter,mem_univ,true_and,ofLex_toLex,Prod.Lex.toLex_lt_toLex]
  rcases lt_trichotomy k i with h|h|h
  · simp [h]
  · subst k
    simp
  simp [not_lt.mpr h.le,h.ne']

/-- Every revealed cell belongs to an earlier row or to the current prefix. -/
theorem frame_mem {C : Finset I} {i : I} {ω : I → Finset J}
    {T : Finset J} (sub : T ⊆ ω i)
    {v : Lex (C × J)} (hv : v ∈ frame C i ω T) :
    (ofLex v).2 ∈ ω (ofLex v).1.val := by
  have ht := (mem_filter.mp hv).2
  dsimp only at ht
  split at ht
  · exact ht
  split at ht
  · next eq => rw [eq]; exact sub ht
  exact False.elim (notMem_empty _ ht)

end PolylogExtractors.Mosaic.Joint

end

/-! ## Reading the tests in row order -/

section

open Classical Finset Function

namespace PolylogExtractors.Mosaic.Joint
open Amplify

variable {I J X : Type} [LinearOrder I] [LinearOrder J] [Fintype J]

/-- Cell test on active rows given the input and previously sampled cells. -/
abbrev Run (I J X : Type) := (C : Finset I) → X → Finset (Lex (C × J)) → Lex (C × J) → Prop

/-- Apply the cell test to the preceding sample history, accepting inactive rows automatically. -/
@[expose] def scan (t : Run I J X) (x : X) : Scan I J :=
  fun C i ω T j => if hi : i ∈ C then t C x (frame C i ω T) (toLex (⟨i,hi⟩,j)) else True

theorem scan_past (t : Run I J X) (x : X) : readsPast (scan t x) := by
  intro C i k hik ω U
  funext T j
  simp only [scan,frame_past _ hik]

theorem scan_trace {t : Run I J X} {x : X} {C : Finset I} {ω : I → Finset J}
    (pass : ∀ i ∈ C, ¬ failed (scan t x C i ω) (ω i)) :
    traceOK (t C) x (join (fun i : C => ω i.val)) := by
  intro v hv
  obtain ⟨⟨i,j⟩,rfl⟩ := toLex.surjective v
  rw [← frame_before C i ω j]
  have h : scan t x C i.val ω (before (ω i.val) j) j :=
    Classical.byContradiction (fun e => pass _ i.property ⟨j,(mem_filter.mp hv).2,e⟩)
  simpa only [scan,dite_eq_left i.property] using h

omit [LinearOrder I] in
theorem nice_inj {S C : Finset I} {ω : I → Finset J} {a : ℕ} (sub : C ⊆ S)
    (ok : nice S a ω) {A : Type} (tag : Lex (C × J) → A)
    (sep : ∀ u v, tag u = tag v → (ofLex u).2 = (ofLex v).2) :
    Set.InjOn tag ↑(join (fun i : C => ω i.val)) := by
  intro u hu v hv eq
  have eu := (mem_filter.mp hu).2
  have ev := (mem_filter.mp hv).2
  have ej := sep u v eq
  rw [← ej] at ev
  exact ofLex.injective (Prod.ext (Subtype.ext
    (ok.2 _ (sub (ofLex u).1.property) _ (sub (ofLex v).1.property) _ eu ev)) ej)

end PolylogExtractors.Mosaic.Joint

end
