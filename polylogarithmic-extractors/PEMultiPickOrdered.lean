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

@[expose] def join (ω : I → Finset J) : Finset (Lex (I × J)) :=
  univ.filter fun v => (ofLex v).2 ∈ ω (ofLex v).1

@[expose] def strip (S : Finset (Lex (I × J))) (i : I) : Finset J :=
  univ.filter fun j => toLex (i,j) ∈ S

theorem strip_join (ω : I → Finset J) : strip (join ω) = ω := by
  ext i j
  simp [strip,join]

theorem join_strip (S : Finset (Lex (I × J))) : join (strip S) = S := by
  ext v
  simp [strip,join]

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
