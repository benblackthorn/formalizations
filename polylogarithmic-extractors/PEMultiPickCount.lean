module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import PEJointCellsTarget

public section
noncomputable section

/-! # A potential for revealing just the new labels in a heavy set -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {I X A : Type} [Fintype X]

/-- Cost of disclosing a set of labels with individual bit budgets. -/
@[expose] def bitSum (d : I → ℕ) (S : Finset I) : ℕ := ∑ i ∈ S, d i

/-- Only the positions in the given set are retained. -/
@[expose] def excerpt [Zero A] (x : I → A) (S : Finset I) : I → A :=
  fun i => if i ∈ S then x i else 0

theorem excerpt_eq [Zero A] {x y : I → A} {S : Finset I} :
    excerpt x S = excerpt y S ↔ ∀ i ∈ S, x i = y i := by
  constructor
  · intro h i hi
    simpa only [excerpt,ite_eq_left hi] using congrFun h i
  intro h
  funext i
  by_cases hi : i ∈ S
  · simp only [excerpt,ite_eq_left hi,h i hi]
  simp only [excerpt,ite_eq_right hi]

/-- Each factor counts the two choices, ignoring a position or requiring
its value. Expanding the product gives the weighted sum over subtuples. -/
@[expose] def factors (d : I → ℕ) (x y : I → A) (S : Finset I) : ℝ :=
  ∏ i ∈ S, ((if y i = x i then (2 : ℝ) ^ d i else 0) + 1)

/-- Total mass of subtuple matches weighted by two raised to their disclosure costs. -/
@[expose] def potential (p : X → ℝ) (f : X → I → A) (d : I → ℕ) (x : I → A)
    (S : Finset I) : ℝ :=
  ∑ t, p t * factors d x (f t) S

/-- No subset of the indicated positions is heavy. -/
@[expose] def light (p : X → ℝ) (f : X → I → A) (d : I → ℕ) (x : I → A)
    (S : Finset I) : Prop :=
  ∀ U ⊆ S, potential p f d x U ≤ 1 + (U.card : ℝ)

variable {p : X → ℝ} {f : X → I → A} {d d' : I → ℕ} {x y : I → A}
  {S U : Finset I}

theorem factors_ge_one (d : I → ℕ) (x y : I → A) (S : Finset I) :
    1 ≤ factors d x y S := by
  refine one_le_prod₀ fun _ _ => le_add_of_nonneg_left ?_
  split <;> positivity

theorem factors_mono (d : I → ℕ) (x y : I → A) (h : U ⊆ S) :
    factors d x y U ≤ factors d x y S := by
  have h' : factors d x y S = factors d x y U * factors d x y (S \ U) := by
    unfold factors
    rw [← prod_union (show Disjoint U (S \ U) from disjoint_sdiff),
      union_sdiff_of_subset h]
  rw [h']
  exact le_mul_of_one_le_right (zero_le_one.trans (factors_ge_one ..)) (factors_ge_one ..)

theorem potential_mono (hp : Source p 0) (h : ∀ i ∈ S, d i ≤ d' i) :
    potential p f d x S ≤ potential p f d' x S := by
  refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (hp.1 t)
  refine prod_le_prod₀ (fun i _ => ?_) (fun i hi => ?_)
  · split <;> positivity
  · refine add_le_add ?_ le_rfl
    split
    · exact pow_le_pow_right₀ one_le_two (h i hi)
    exact le_rfl

theorem light.congr (h : light p f d x S) (hx : ∀ i ∈ S, x i = y i) :
    light p f d y S := by
  intro U hu
  refine le_trans (le_of_eq ?_) (h U hu)
  refine sum_congr rfl fun t _ => congrArg (p t * ·) (prod_congr rfl fun i hi => ?_)
  rw [hx i (hu hi)]

theorem light.mono (h : light p f d x S) (hs : U ⊆ S) :
    light p f d x U := fun V hv => h V (hv.trans hs)

theorem light.lower (h : light p f d x S) (hp : Source p 0)
    (hd : ∀ i ∈ S, d' i ≤ d i) :
    light p f d' x S :=
  fun V hv => (potential_mono hp (fun i hi => hd i (hv hi))).trans (h V hv)

theorem light.empty (hp : Source p 0) (f : X → I → A) (d : I → ℕ) (x : I → A) :
    light p f d x ∅ := by
  intro U hu
  have he : U = ∅ := by simpa using hu
  simp [he,potential,factors,hp.2.1]

theorem light.atom [Zero A] (h : light p f d x S) (hp : Source p 0) :
    marginalLaw p (fun t => excerpt (f t) S) (excerpt x S) * (2 : ℝ)^bitSum d S ≤
      1 + (S.card : ℝ) := by
  refine le_trans ?_ (h S Subset.rfl)
  rw [marginalLaw,sum_mul]
  refine sum_le_sum fun t _ => ?_
  split
  · next he =>
    refine mul_le_mul_of_nonneg_left ?_ (hp.1 t)
    rw [bitSum,← prod_pow_eq_pow_sum]
    refine prod_le_prod₀ (fun _ _ => by positivity) fun i hi => ?_
    rw [ite_eq_left (excerpt_eq.mp he i hi)]
    exact le_add_of_nonneg_right zero_le_one
  rw [zero_mul]
  exact mul_nonneg (hp.1 t) (zero_le_one.trans (factors_ge_one ..))

end PolylogExtractors.Mosaic.Joint

end

/-! ## Mixed differences on an integer box -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {I : Type}

/-- Cancellation when a summand does not change in one direction. -/
theorem toggle_zero {S : Finset I} {i : I} (hi : i ∈ S) (f : Finset I → ℂ)
    (h : ∀ U ⊆ S.erase i, f (insert i U) = f U) :
    ∑ U ∈ S.powerset, (-1:ℂ)^U.card * f U = 0 := by
  conv_lhs => arg 1; rw [← insert_erase hi]
  rw [sum_powerset_insert (notMem_erase _ _),← sum_add_distrib]
  refine sum_eq_zero fun U hu => ?_
  have hs := mem_powerset.mp hu
  have hn : i ∉ U := notMem_mono hs (notMem_erase _ _)
  rw [h U hs,card_insert_of_notMem hn,pow_succ,mul_neg_one,neg_mul,add_neg_cancel]

/-- Lower coordinates in `U` by one, leaving zeros unchanged. -/
@[expose] def corner (z : I → ℕ) (U : Finset I) : I → ℕ :=
  fun i => if i ∈ U then z i - 1 else z i

theorem corner_le (z : I → ℕ) (U : Finset I) (i : I) : corner z U i ≤ z i := by
  unfold corner
  split <;> omega

theorem corner_ge (z : I → ℕ) (U : Finset I) (i : I) : z i - 1 ≤ corner z U i := by
  unfold corner
  split <;> omega

variable [Fintype I]

/-- Coordinates of the count vector where a backward step is possible. -/
@[expose] def positiveSet (z : I → ℕ) := univ.filter fun i => 0 < z i

/-- Nonnegative integer vectors with every coordinate at most `R`. -/
@[expose] def box (I : Type) [Fintype I] (R : ℕ) : Finset (I → ℕ) :=
  Fintype.piFinset fun _ => range (R+1)

theorem box_mem {R : ℕ} {z : I → ℕ} :
    z ∈ box I R ↔ ∀ i, z i ≤ R := by
  simp only [box,Fintype.mem_piFinset,mem_range,Nat.lt_succ_iff]

theorem box_card (R : ℕ) : (box I R).card = (R+1)^Fintype.card I := by
  simp [box,Fintype.card_piFinset]

/-- Mixed backward difference of `A` over the positive coordinates of `z`. -/
@[expose] def mixed (A : (I → ℕ) → ℂ) (z : I → ℕ) :=
  ∑ U ∈ (positiveSet z).powerset, (-1:ℂ)^U.card * A (corner z U)

private theorem swap_corners (R : ℕ) (S : (I → ℕ) → Finset I)
    (F : (I → ℕ) → Finset I → ℂ) :
    ∑ z ∈ box I R, ∑ U ∈ (S z).powerset, F z U =
      ∑ U : Finset I, ∑ z ∈ (box I R).filter (fun z => U ⊆ S z), F z U := by
  simp_rw [sum_filter]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext U
  simp

private theorem shift_corners (R : ℕ) (U : Finset I) (F : (I → ℕ) → ℂ) :
    (∑ z ∈ (box I R).filter (fun z => U ⊆ positiveSet z), F (corner z U)) =
      ∑ z ∈ (box I R).filter (fun z => U ⊆ univ.filter fun i => z i < R), F z := by
  let up (z : I → ℕ) (i : I) := if i ∈ U then z i + 1 else z i
  refine sum_bij' (fun z _ => corner z U) (fun z _ => up z) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    obtain ⟨hb,ha⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨box_mem.mpr (fun i => (corner_le z U i).trans
      (box_mem.mp hb i)), fun i hi => mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    have h₁ := box_mem.mp hb i
    have h₂ := (mem_filter.mp (ha hi)).2
    rw [corner,ite_eq_left hi]
    omega
  · intro z hz
    obtain ⟨hb,ha⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨box_mem.mpr ?_,fun i hi =>
      mem_filter.mpr ⟨mem_univ _,by simp [up,hi]⟩⟩
    intro i
    by_cases hi : i ∈ U
    · simpa only [up,ite_eq_left hi] using Nat.succ_le_of_lt (mem_filter.mp (ha hi)).2
    simpa only [up,ite_eq_right hi] using box_mem.mp hb i
  · intro z hz
    funext i
    by_cases hi : i ∈ U
    · have h : 0 < z i := (mem_filter.mp ((mem_filter.mp hz).2 hi)).2
      simp only [up,corner,ite_eq_left hi,Nat.sub_add_cancel h]
    simp [up,corner,hi]
  intro z _
  funext i
  by_cases hi : i ∈ U <;> simp [up,corner,hi]

theorem mixed_sum (A : (I → ℕ) → ℂ) (R : ℕ) :
    ∑ z ∈ box I R, mixed A z = A (fun _ => R) := by
  let S (z : I → ℕ) := univ.filter (fun i => z i < R)
  have eq : (∑ z ∈ box I R, mixed A z) =
      ∑ z ∈ box I R, ∑ U ∈ (S z).powerset, (-1:ℂ)^U.card * A z := by
    unfold mixed
    rw [swap_corners,swap_corners]
    exact sum_congr rfl fun U _ => shift_corners R U (fun z => (-1:ℂ)^U.card * A z)
  rw [eq,sum_eq_single_of_mem (fun _ => R) (box_mem.mpr (fun _ => le_rfl))]
  · simp [S]
  intro z hz hn
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have hm : i ∈ S z := mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne (box_mem.mp hz i) hi⟩
  exact toggle_zero hm (fun _ => A z) (fun _ _ => rfl)

end PolylogExtractors.Mosaic.Joint

end

/-! ## Truncating the inclusion-exclusion polynomial at a vector of degrees -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {I J : Type} {L S : Finset J} {z w : I → ℕ} {i : I}

/-- A position belongs to one word. -/
@[expose] def counts (owner : J → I) (L : Finset J) (i : I) : ℕ :=
  (L.filter fun j => owner j = i).card

theorem counts_pos {owner : J → I} :
    0 < counts owner L i ↔ i ∈ L.image owner := by
  simp only [counts,card_pos,Finset.Nonempty,mem_filter,mem_image]

theorem counts_mono (owner : J → I) (hs : S ⊆ L) : counts owner S ≤ counts owner L :=
  fun _ => card_le_card (filter_subset_filter _ hs)

theorem counts_total [Fintype I] (owner : J → I) (S : Finset J) :
    bitSum (counts owner S) univ = S.card :=
  (card_eq_sum_card_fiberwise (f := owner) (t := univ) (fun _ _ => mem_univ _)).symm

theorem counts_image (owner : J → I) (S : Finset J) :
    bitSum (counts owner S) (S.image owner) = S.card :=
  (card_eq_sum_card_fiberwise (f := owner) (t := S.image owner)
    (fun _ h => mem_image_of_mem _ h)).symm

/-- The coefficient sum is the product of the truncated inclusion-exclusion
series of the words. Grouping the terms by position set avoids multiplicities. -/
@[expose] def truncation (owner : J → I) (L : Finset J) (z : I → ℕ) : ℂ :=
  ∑ S ∈ L.powerset, (-1:ℂ)^S.card * (if counts owner S ≤ z then 1 else 0)

theorem truncation_empty (owner : J → I) (z : I → ℕ) :
    truncation owner ∅ z = 1 := by
  have h : counts owner ∅ ≤ z := fun i => by simp [counts]
  simp [truncation,h]

theorem truncation_congr (owner : J → I) (h : ∀ i ∈ L.image owner, z i = w i) :
    truncation owner L z = truncation owner L w := by
  have aux : ∀ {a b : I → ℕ}, (∀ i ∈ L.image owner, a i = b i) →
      ∀ S ⊆ L, counts owner S ≤ a → counts owner S ≤ b := by
    intro a b he S hs ha i
    by_cases hm : i ∈ L.image owner
    · rw [← he i hm]
      exact ha i
    exact (counts_mono owner hs i).trans
      ((not_lt.mp (mt counts_pos.mp hm)).trans (Nat.zero_le _))
  refine sum_congr rfl fun S hs => ?_
  have iff : counts owner S ≤ z ↔ counts owner S ≤ w :=
    ⟨aux h S (mem_powerset.mp hs),aux (fun i hi => (h i hi).symm) S (mem_powerset.mp hs)⟩
  rw [iff]

theorem truncation_zero {owner : J → I} (hi : i ∈ L.image owner)
    (hc : counts owner L i ≤ z i) :
    truncation owner L z = 0 := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  apply toggle_zero hj (fun S => if counts owner S ≤ z then 1 else 0)
  intro S hs
  have h : S ⊆ L := hs.trans (erase_subset _ _)
  have iff : counts owner (insert j S) ≤ z ↔ counts owner S ≤ z := by
    refine ⟨fun ht => (counts_mono owner (subset_insert _ _)).trans ht,?_⟩
    intro ht i
    by_cases he : owner j = i
    · subst i
      exact (counts_mono owner (insert_subset hj h) _).trans hc
    simpa only [counts,filter_insert,ite_eq_right he] using ht i
  rw [iff]

variable [Fintype J] [Fintype I]

/-- Every surviving monomial uses at most the sum of the coordinate budgets. -/
theorem truncation_sparse (owner : J → I) (L : Finset J) {Q : ℕ}
    (hz : bitSum z univ ≤ Q) :
    truncation owner L z =
      ∑ S ∈ (univ : Finset (Finset J)).filter (fun S => S.card ≤ Q),
        ((-1:ℂ)^S.card * (if counts owner S ≤ z then 1 else 0)) *
          (if S ⊆ L then 1 else 0) := by
  let F (S : Finset J) :=
    ((-1:ℂ)^S.card * (if counts owner S ≤ z then 1 else 0)) *
      (if S ⊆ L then 1 else 0)
  trans ∑ S, F S
  · simp only [F,mul_ite,mul_one,mul_zero]
    rw [← sum_filter]
    unfold truncation
    refine sum_congr ?_ fun _ _ => by simp [mul_ite]
    ext S
    simp
  symm
  refine sum_subset (filter_subset ..) fun S _ hn => ?_
  have he : ¬ counts owner S ≤ z := by
    intro hs
    apply hn
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [← counts_total owner S]
    exact (sum_le_sum (fun i _ => hs i)).trans hz
  simp [he]

end PolylogExtractors.Mosaic.Joint

end
