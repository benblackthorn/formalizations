module

public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import PEMultiPickCount
public import PEMultiPickTags

public section
noncomputable section

/-! # Public lists of extensions of a disclosed tuple -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {I X A : Type} [Fintype X] [Zero A]

/-- The summed weight of extensions by a fixed tuple on V. -/
@[expose] def gain (p : X → ℝ) (f : X → I → A) (d : I → ℕ)
    (x : I → A) (W V : Finset I) (z : I → A) : ℝ :=
  ∑ t, if excerpt (f t) V = z then p t * factors d x (f t) W * (2 : ℝ)^bitSum d V else 0

variable {p : X → ℝ} {f : X → I → A} {d : I → ℕ} {x y : I → A}
  {W V U : Finset I}

theorem gain_nonneg (hp : Source p 0) (f : X → I → A) (d : I → ℕ)
    (x : I → A) (W V : Finset I) (z : I → A) : 0 ≤ gain p f d x W V z :=
  sum_nonneg fun t _ => ite_nonneg
    (mul_nonneg (mul_nonneg (hp.1 t) (zero_le_one.trans (factors_ge_one ..))) (by positivity))
    le_rfl

theorem gain_mono (hp : Source p 0) (h : U ⊆ W) (z : I → A) :
    gain p f d x U V z ≤ gain p f d x W V z := by
  apply sum_le_sum
  intro t _
  split
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (factors_mono d x (f t) h) (hp.1 t)) (by positivity)
  exact le_rfl

theorem gain_agree (p : X → ℝ) (f : X → I → A) (d : I → ℕ) (V : Finset I)
    (z : I → A) (h : ∀ i ∈ W, x i = y i) :
    gain p f d x W V z = gain p f d y W V z := by
  refine sum_congr rfl fun t _ => ?_
  have he : factors d x (f t) W = factors d y (f t) W := by
    refine prod_congr rfl fun i hi => ?_
    rw [h i hi]
  rw [he]

theorem gain_total [Fintype I] [Fintype A] (p : X → ℝ) (f : X → I → A)
    (d : I → ℕ) (x : I → A) (W V : Finset I) :
    ∑ z, gain p f d x W V z = potential p f d x W * (2 : ℝ)^bitSum d V := by
  unfold gain potential
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_eq_single_of_mem (excerpt (f t) V) (mem_univ _), ite_eq_left rfl]
  exact fun z _ hz => ite_eq_right hz.symm

private theorem gain_expand (p : X → ℝ) (f : X → I → A)
    (d : I → ℕ) (x : I → A) (S W : Finset I) :
    potential p f d x S =
      ∑ V ∈ (S \ W).powerset, gain p f d x (S ∩ W) V (excerpt x V) := by
  unfold potential gain
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  have split : factors d x (f t) S =
      factors d x (f t) (S ∩ W) * factors d x (f t) (S \ W) := by
    unfold factors
    rw [mul_comm, ← prod_union (disjoint_sdiff_inter _ _), sdiff_union_inter]
  rw [split, ← mul_assoc]
  unfold factors
  rw [prod_add_one (s := S \ W),mul_sum]
  refine sum_congr rfl fun V _ => ?_
  rw [prod_ite_zero, prod_pow_eq_pow_sum, mul_ite, mul_zero]
  exact if_congr excerpt_eq.symm rfl rfl

theorem potential_split (p : X → ℝ) (f : X → I → A) (d : I → ℕ)
    (x : I → A) (S W : Finset I) :
    potential p f d x S = potential p f d x (S ∩ W) +
      ∑ V ∈ (S \ W).powerset.erase ∅, gain p f d x (S ∩ W) V (excerpt x V) := by
  rw [gain_expand p f d x S W, ← add_sum_erase _ _ (show ∅ ∈ (S \ W).powerset by simp)]
  congr 1
  simp [gain,potential,excerpt_eq,bitSum]

end PolylogExtractors.Mosaic.Joint

end

/-! ## A witness with only new coordinates -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {I X A : Type} [Fintype X] [Zero A]

private theorem subsets_aux (S : Finset I) (t : ℝ) (ht : 0 ≤ t)
    (hS : S.card * t ≤ 1/2) :
    ∑ V ∈ S.powerset, t ^ V.card ≤ 1 + 2 * (S.card * t) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i U hi ih =>
    rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one] at hS
    have hu : U.card * t ≤ 1/2 := by linarith
    specialize ih hu
    have step : ∑ V ∈ U.powerset, t ^ (insert i V).card =
        (∑ V ∈ U.powerset, t ^ V.card) * t := by
      rw [sum_mul]
      refine sum_congr rfl fun V hV => ?_
      rw [card_insert_of_notMem (fun e => hi (mem_powerset.mp hV e)), pow_succ]
    have h' := mul_le_mul_of_nonneg_right (show ∑ V ∈ U.powerset, t ^ V.card ≤ 2
      by linarith) ht
    rw [sum_powerset_insert hi, step, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    linarith

theorem subsets_unit (S : Finset I) {a : ℕ} (hs : 2*S.card ≤ 2^a) :
    ∑ V ∈ S.powerset.erase ∅, 1/(2 : ℝ)^(a*V.card) ≤ 1 := by
  have h : (S.card : ℝ) * (1/(2:ℝ)^a) ≤ 1/2 := by
    have hm : (2:ℝ)*S.card ≤ 2^a := by exact_mod_cast hs
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have bound := subsets_aux S _ (by positivity) h
  rw [← add_sum_erase _ _ (show ∅ ∈ S.powerset by simp), card_empty, pow_zero] at bound
  simp only [pow_mul, one_div, ← inv_pow]
  simp only [one_div, ← inv_pow] at h bound
  linarith

variable {p : X → ℝ} {f : X → I → A} {d : I → ℕ} {x : I → A} {W S : Finset I}

theorem witness (hp : Source p 0) (hw : light p f d x W)
    (hs : ¬ light p f d x (W ∪ S))
    {a : ℕ} (ha : 2*S.card ≤ 2^a) :
    ∃ V ⊆ S, V.Nonempty ∧
        1/(2:ℝ)^(a*V.card) < gain p f d x W V (excerpt x V) := by
  unfold light at hs
  push Not at hs
  obtain ⟨U,hu,bad⟩ := hs
  have sub : U \ W ⊆ S := by
    intro i hi
    have h := mem_sdiff.mp hi
    exact (mem_union.mp (hu h.1)).resolve_left h.2
  have old := hw (U ∩ W) inter_subset_right
  have smaller : (U ∩ W).card < U.card := by
    apply card_lt_card
    refine ⟨inter_subset_left, fun h => ?_⟩
    exact bad.not_ge (hw U (h.trans inter_subset_right))
  have gap : ((U ∩ W).card : ℝ)+1 ≤ U.card := by exact_mod_cast smaller
  rw [potential_split p f d x U W] at bad
  by_contra! none
  have bound : ∑ V ∈ (U \ W).powerset.erase ∅,
      gain p f d x (U ∩ W) V (excerpt x V) ≤ 1 := by
    refine le_trans (sum_le_sum ?_) (subsets_unit (U \ W)
      ((Nat.mul_le_mul_left _ (card_le_card sub)).trans ha))
    intro V hv
    have h := mem_erase.mp hv
    exact (gain_mono hp inter_subset_right _).trans
      (none V ((mem_powerset.mp h.2).trans sub) (ne_empty_iff_nonempty.mp h.1))
  linarith

end PolylogExtractors.Mosaic.Joint

end

/-! ## Number of possible label tuples in an extension -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {I X A : Type} [Fintype X] [Fintype I] [Fintype A] [Zero A]

/-- The possible next tuples, determined before the new labels are revealed. -/
@[expose] def options (p : X → ℝ) (f : X → I → A) (d : I → ℕ)
    (x : I → A) (W V : Finset I) (a : ℕ) :=
  univ.filter fun z => 1/(2 : ℝ)^(a*V.card) < gain p f d x W V z

variable {p : X → ℝ} {f : X → I → A} {d : I → ℕ} {x y : I → A}
  {W S : Finset I} {a : ℕ}

theorem options_size (hp : Source p 0) (hw : light p f d x W)
    (ha : Fintype.card I + 1 ≤ 2^a) (V : Finset I) :
    (options p f d x W V a).card ≤ 2^(a*V.card+a+bitSum d V) := by
  let O := options p f d x W V a
  have hs : (O.card : ℝ) * (1/(2 : ℝ)^(a*V.card)) ≤
      (2:ℝ)^a * 2^bitSum d V := by
    calc
      _ = ∑ _z ∈ O, 1/(2 : ℝ)^(a*V.card) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ z ∈ O, gain p f d x W V z :=
        sum_le_sum fun _ h => (mem_filter.mp h).2.le
      _ ≤ ∑ z, gain p f d x W V z :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ =>
          gain_nonneg hp _ _ _ _ _ _
      _ ≤ _ := by
        rw [gain_total]
        refine mul_le_mul_of_nonneg_right ((hw W Subset.rfl).trans ?_) (by positivity)
        have h := (Nat.add_le_add_right (card_le_univ W) 1).trans ha
        rw [add_comm]
        exact_mod_cast h
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),mul_comm,← pow_add,← pow_add] at hs
  rw [Nat.add_assoc]
  exact_mod_cast hs

theorem reveal_set (hp : Source p 0) (hw : light p f d y W) (he : ∀ i ∈ W, x i = y i)
    (hs : ¬ light p f d x (W ∪ S))
    (ha : 2 * Fintype.card I ≤ 2^a) :
    ∃ V ∈ S.powerset.erase ∅, excerpt x V ∈ options p f d y W V a := by
  obtain ⟨V,hV,hn,hg⟩ := witness hp (hw.congr fun i hi => (he i hi).symm) hs
    ((Nat.mul_le_mul_left _ (card_le_univ S)).trans ha)
  refine ⟨V,mem_erase.mpr ⟨hn.ne_empty,mem_powerset.mpr hV⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  rw [gain_agree p f d V _ (show ∀ i ∈ W, y i = x i from fun i hi => (he i hi).symm)]
  exact hg

end PolylogExtractors.Mosaic.Joint

end

/-! ## Rank accounting for successive choices on either side -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {I X Y : Type} [Fintype X] [Fintype Y]

omit [Fintype X] in
private theorem rank_over_sum (s : Finset I) (M : I → Matrix X Y ℂ) :
    (∑ i ∈ s, M i).rank ≤ ∑ i ∈ s, (M i).rank := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    refine le_trans ?_ (Nat.add_le_add_left ih (M i).rank)
    rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin,
      ← Matrix.finrank_range_mulVecLin, Matrix.mulVecLin_add]
    exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
      (Submodule.finrank_add_le_finrank_add_finrank _ _)

omit [Fintype X] in
theorem variable_sum (s : Finset I) (A : I → X → Y → ℂ) {K : ℕ}
    (k : I → ℕ) (hs : ∑ i ∈ s, (2:ℕ) ^ k i ≤ 2 ^ K)
    (h : ∀ i ∈ s, Price (k i) (A i)) :
    Price K (fun x y => ∑ i ∈ s, A i x y) := by
  have e : Matrix.of (fun x y => ∑ i ∈ s, A i x y) = ∑ i ∈ s, Matrix.of (A i) := by
    ext x y
    simp only [Matrix.sum_apply,Matrix.of_apply]
  rw [Price,e]
  exact (rank_over_sum s (fun i => Matrix.of (A i))).trans
    ((sum_le_sum fun i hi => show (Matrix.of (A i)).rank ≤ 2^k i from h i hi).trans hs)

/-- Overlapping choices are allowed. The sending party chooses one witness
using its input alone. -/
theorem paste_left [Nonempty I] (s : Finset I) {K : ℕ} (k : I → ℕ)
    (F : X → Y → ℂ) (P : X → Prop) (Q : I → X → Prop)
    (hs : (∑ i ∈ s, (2:ℕ) ^ k i) ≤ 2 ^ K)
    (cover : ∀ x, P x → ∃ i ∈ s, Q i x)
    (branches : ∀ i ∈ s, Price (k i) (fun x y => if Q i x then F x y else 0)) :
    Price K (fun x y => if P x then F x y else 0) := by
  let tag (x : X) := if h : P x then (cover x h).choose else Classical.arbitrary I
  have ht (x : X) (h : P x) : tag x ∈ s ∧ Q (tag x) x := by
    rw [show tag x = _ from dite_eq_left h]
    exact (cover x h).choose_spec
  let A (i : I) (x : X) (y : Y) : ℂ :=
    (if P x ∧ tag x = i then 1 else 0) * (if Q i x then F x y else 0)
  have eq : (fun x y => if P x then F x y else 0) = (fun x y => ∑ i ∈ s, A i x y) := by
    funext x y
    by_cases h : P x
    · obtain ⟨h₁,h₂⟩ := ht x h
      rw [sum_eq_single_of_mem (tag x) h₁]
      · simp [A,h,h₂]
      intro j _ hj
      simp [A,hj.symm]
    simp [A,h]
  rw [eq]
  refine variable_sum s A k hs fun i hi => ?_
  have h : Price 0 (fun (x : X) (_ : Y) => if P x ∧ tag x = i then 1 else 0) := by
    simpa only [mul_one] using
      Price.sep (fun x => if P x ∧ tag x = i then 1 else 0) (fun _ : Y => (1:ℂ))
  simpa only [A, zero_add] using h.mul (branches i hi)

theorem paste_left_fixed [Nonempty I] (s : Finset I) {K L : ℕ}
    (F : X → Y → ℂ) (P : X → Prop) (Q : I → X → Prop)
    (hs : s.card ≤ 2 ^ K) (cover : ∀ x, P x → ∃ i ∈ s, Q i x)
    (branches : ∀ i ∈ s, Price L (fun x y => if Q i x then F x y else 0)) :
    Price (K+L) (fun x y => if P x then F x y else 0) := by
  refine paste_left s (fun _ => L) F P Q ?_ cover branches
  rw [sum_const,smul_eq_mul,pow_add]
  exact Nat.mul_le_mul_right _ hs

theorem swap_price {F : X → Y → ℂ} {K : ℕ} (h : Price K F) :
    Price K (fun y x => F x y) := by
  change (Matrix.of F).transpose.rank ≤ _
  rw [Matrix.rank_transpose]
  exact h

end PolylogExtractors.Mosaic.Joint

end

/-! ## A rank budget charged only to newly disclosed indices -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {I : Type} {a : ℕ} {S V : Finset I}

/-- Bit cost reserved for the remaining unknown positions. -/
@[expose] def reserve (a : ℕ) (d : I → ℕ) (S : Finset I) : ℕ :=
  bitSum d S + (3*a+2)*S.card

/-- Index choice is charged separately, by a sum over all nonempty subsets. -/
@[expose] def packet (a : ℕ) (d : I → ℕ) (S V : Finset I) : ℕ :=
  a*V.card+a+bitSum d V + (V.card + reserve a d (S \ V))

theorem packet_cost (d : I → ℕ) (hv : V ⊆ S) (hn : V.Nonempty) :
    packet a d S V + a*V.card + 1 ≤ reserve a d S := by
  have hd : bitSum d V + bitSum d (S \ V) = bitSum d S := by
    rw [bitSum,bitSum,bitSum,← sum_union disjoint_sdiff,union_sdiff_of_subset hv]
  have hc : V.card + (S \ V).card = S.card := by
    rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_of_subset hv]
  have h₁ : a ≤ a*V.card := Nat.le_mul_of_pos_right _ hn.card_pos
  have h₂ := hn.card_pos
  rw [packet,reserve,reserve,← hd,← hc,Nat.mul_add]
  simp only [Nat.add_mul,Nat.mul_assoc]
  omega

theorem packet_total (d : I → ℕ) (hs : 2*S.card ≤ 2^a) :
    ∑ V ∈ S.powerset.erase ∅, (2:ℕ) ^ packet a d S V ≤ 2^(reserve a d S - 1) := by
  let k := reserve a d S - 1
  have h : ∑ V ∈ S.powerset.erase ∅, (2:ℝ) ^ packet a d S V ≤ 2^k := by
    apply (div_le_one₀ (by positivity : (0:ℝ) < 2^k)).mp
    rw [sum_div]
    refine le_trans (sum_le_sum ?_) (subsets_unit S hs)
    intro V hV
    obtain ⟨hne,hsub⟩ := mem_erase.mp hV
    have less := packet_cost (a := a) d (mem_powerset.mp hsub) (ne_empty_iff_nonempty.mp hne)
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
    exact pow_le_pow_right₀ one_le_two (show packet a d S V + a*V.card ≤ k by
      unfold k; omega)
  exact_mod_cast h

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- At a step the sender either halts with a locally determined value or
specifies a nonempty set of new label positions. -/
theorem by_packet (d : I → ℕ) (hs : 2*S.card ≤ 2^a) (hn : S.Nonempty)
    (P R : X → Prop) (Q : Finset I → X → Prop) (F : X → Y → ℂ)
    (halt : ∀ x, P x → R x → ∀ y, F x y = 1)
    (choice : ∀ x, P x → ¬ R x → ∃ V ∈ S.powerset.erase ∅, Q V x)
    (branches : ∀ V ∈ S.powerset.erase ∅,
      Price (packet a d S V) (fun x y => if Q V x then F x y else 0)) :
    Price (reserve a d S) (fun x y => if P x then F x y else 0) := by
  let k := reserve a d S - 1
  have done : Price k (fun (x : X) (_ : Y) => if P x ∧ R x then (1:ℂ) else 0) := by
    apply Price.mono (L := 0) _ (Nat.zero_le _)
    simpa only [mul_one] using
      Price.sep (fun x => if P x ∧ R x then 1 else 0) (fun _ : Y => (1:ℂ))
  have rest : Price k (fun x y => if P x ∧ ¬ R x then F x y else 0) := by
    convert paste_left _ (packet a d S) F (fun x => P x ∧ ¬ R x) Q (packet_total d hs)
      (fun x h => choice x h.1 h.2) branches using 1
    funext x y
    by_cases h : P x ∧ ¬ R x <;> simp [h]
  have eq : (fun x y => if P x then F x y else 0) =
      (fun x y => (if P x ∧ R x then (1:ℂ) else 0) +
        (if P x ∧ ¬ R x then F x y else 0)) := by
    funext x y
    by_cases hp : P x
    · by_cases hr : R x
      · simp [hp,hr,halt x hp hr y]
      simp [hp,hr]
    simp [hp]
  rw [eq]
  exact (done.add rest).mono (by
    have h := hn.card_pos
    unfold k reserve
    rw [Nat.add_mul]
    omega)

end PolylogExtractors.Mosaic.Joint

end
