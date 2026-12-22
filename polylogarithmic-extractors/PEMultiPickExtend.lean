module

public import PEHighPathJoint

public section
noncomputable section

/-! # Row tests on the union and intersection of two paths -/

section

open Classical Finset
open scoped symmDiff

namespace PolylogExtractors.Mosaic
open Amplify

variable {I J X Y V : Type} [LinearOrder I] {S T : Finset I} {π γ : ℝ}

/-- Square the local test precisely on the overlap `G` of two paths. -/
@[expose] def joined (F : I → V → ℝ) (G : Finset I) (i : I) : V → ℝ :=
  if i ∈ G then fun w => (F i w)^2 else F i

private theorem joined_product (F : I → V → ℝ) (w : I → V) :
    (∏ i ∈ S, F i (w i)) * (∏ i ∈ T, F i (w i)) =
    ∏ i ∈ S ∪ T, joined F (S ∩ T) i (w i) := by
  have sub : S ∩ T ⊆ S ∪ T := inter_subset_left.trans subset_union_left
  have e := prod_ite_mem (S ∪ T) (S ∩ T) (fun i => F i (w i))
  rw [inter_eq_right.mpr sub] at e
  rw [← prod_union_inter, ← e, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S ∩ T <;> simp [joined, hi, sq]

theorem joined_box [Fintype X] [Fintype Y] (p : X → ℝ) (q : Y → ℝ)
    (left : X → Finset I → I → Prop) (right : Y → Finset I → I → Prop)
    (F : I → V → ℝ) (w : X → Y → I → V) :
    let G := traceOK (bothChecks left right)
    let z := fun i (u : X × Y) => F i (w u.1 u.2 i)
    (∑ u : X × Y, p u.1 * q u.2 * term G z S u * term G z T u) =
      onBox p q (crossing left S T, crossing right S T)
        (fun x y => ∏ i ∈ S ∪ T, joined F (S ∩ T) i (w x y i)) := by
  intro G z
  rw [Fintype.sum_prod_type]
  simp only [term,G,z,onBox,crossing,sum_filter,trace_both,ite_sum_zero]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases a : traceOK left x S <;> by_cases b : traceOK left x T <;>
    by_cases c : traceOK right y S <;> by_cases d : traceOK right y T <;>
    simp [a,b,c,d,mul_assoc,joined_product]

theorem joined_cost [Fintype V] (F : I → V → ℝ)
    (hg : 0 ≤ γ) (one : ∀ i, |avg (F i)| ≤ γ)
    (two : ∀ i, |avg (fun w => (F i w)^2)| ≤ π/(1-π)+γ) :
    (∏ i ∈ S ∪ T, (|avg (joined F (S ∩ T) i)| + γ)) ≤
      (2*γ) ^ (S ∆ T).card * (π/(1-π) + 2*γ) ^ (S ∩ T).card := by
  have sub : S ∩ T ⊆ S ∪ T := inter_subset_left.trans subset_union_left
  have cut : (S ∪ T) \ (S ∩ T) = S ∆ T := (symmDiff_eq_sup_sdiff_inf S T).symm
  calc
    _ ≤ ∏ i ∈ S ∪ T, if i ∈ S ∩ T then π/(1-π) + 2*γ else 2*γ := by
      refine prod_le_prod₀ (fun _ _ => add_nonneg (abs_nonneg _) hg) fun i _ => ?_
      unfold joined
      split
      · linarith only [two i]
      · linarith only [one i]
    _ = _ := by
      rw [prod_ite, filter_mem_eq_inter, inter_eq_right.mpr sub, ← sdiff_eq_filter, cut,
        prod_const,prod_const,mul_comm]

end PolylogExtractors.Mosaic

end

/-! ## Parameters used by both row estimates -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic
open Amplify
local notation "𝔽" => ZMod 2

variable {I J B K X Y : Type} [Fintype J] [Fintype B]
  [DecidableEq J] [Field K] [Algebra 𝔽 K] [Fintype K] {d e f l a t : ℕ}
  {π γ : ℝ} {hit : I → J → Word d → Prop} {M : Mixer I J B K e f l d}

/-- The number of hits under a uniform row has the specified binomial
law. The last two bounds pay respectively for truncation and for
comparison of the grid to that law. We use t = 128*a+1 so that
Mosaic.ideal applies and 16*2^(-floor(t/2)) ≤ 2^(-50*a).
PEExactGridCosts proves that even 2*t lies within the row length. -/
structure RowLaw (hit : I → J → Word d → Prop) (a t D e : ℕ) (π γ : ℝ) : Prop where
  bits : 2 ≤ a
  alphabet : Fintype.card J = 2^a
  width : d ≤ 3*a
  large : 128*a ≤ t
  odd : Odd t
  positive : 0 < π
  small : π ≤ 1/2
  distribution : ∃ (k : ℕ) (μ : ℝ), (∀ i j, (univ.filter (hit i j)).card = k) ∧
    μ = (k:ℝ) / 2^d ∧ μ ≤ 1 ∧ (Fintype.card J:ℝ)*μ ≤ a ∧ π = (1-μ)^Fintype.card J
  tail : 16 / (2:ℝ)^(t/2) ≤ γ
  loss : (2:ℝ)^(12*a*t) * rowError D e ≤ γ

variable {D : ℕ}

omit [DecidableEq J] in
theorem RowLaw.gamma (h : RowLaw hit a t D e π γ) : 0 ≤ γ :=
  (by positivity : 0 ≤ 16 / (2:ℝ)^(t/2)).trans h.tail

theorem RowLaw.score (h : RowLaw hit a t D e π γ) (i : I) :
    |avg (scoreRow (hit i) t π)| ≤ γ ∧
    |avg (fun w => (scoreRow (hit i) t π w)^2)| ≤ π/(1-π) + γ := by
  obtain ⟨k,μ,hk,hm,hu,hl,hp⟩ := h.distribution
  exact uniform_scores (le_trans (by decide : 1 ≤ 2) h.bits) h.alphabet (hk i)
    hm hu hl h.large h.odd hp h.small h.tail

theorem RowLaw.choose (h : RowLaw hit a t D e π γ) (i : I) :
    |avg (fun w => (Nat.choose (rowCount (hit i) w) t : ℝ))| ≤ γ := by
  obtain ⟨k,μ,hk,hm,hu,hl,_⟩ := h.distribution
  exact uniform_binomial (le_trans (by decide : 1 ≤ 2) h.bits) h.alphabet (hk i) hm hu hl
    ((Nat.mul_le_mul_right a (by decide : 8 ≤ 128)).trans h.large)
    ((div_le_div_of_nonneg_right (by norm_num) (by positivity)).trans h.tail)

variable [LinearOrder I] [Fintype I] [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ}

theorem compare_paths (good : M.Good (2*t)) (spec : RowLaw hit a t (Fintype.card B) e π γ)
    (hp : Source p 0) (hq : Source q 0) (x : X → Slot I J B → Site e f l)
    (y : Y → Slot I J B → Site e f l) (P Q : Finset I)
    (F : I → Row J d → ℝ) (hf : ∀ i, RowTest (hit i) t π (F i)) :
    |onBox p q (crossing (rowChecks p x) P Q, crossing (rowChecks q y) P Q) (fun u v =>
      ∏ i ∈ P ∪ Q, F i (M.eval (x u + y v) i))| ≤ ∏ i ∈ P ∪ Q, (|avg (F i)| + γ) := by
  have ht := spec.large
  have ha := spec.bits
  exact good.compare hp hq x y (fun _ h => ⟨crossing_caps x hp h, crossing_caps y hq h⟩)
    (Subset.refl (P ∪ Q)) hit F ha (by omega) spec.alphabet.le spec.width
    spec.positive.le spec.small hf spec.loss

end PolylogExtractors.Mosaic

end

/-! ## Paying for the cell and row character expansions -/

section

namespace PolylogExtractors.Mosaic

variable {e a t D : ℕ}

theorem cell_loss (he : 318*(a:ℝ) ≤ tagSlack*e) :
    rowError 1 e * 2^(3*a) ≤ 1 / (2:ℝ)^(50*a) := by
  unfold rowError
  rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0:ℝ) < 2),
    one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le one_le_two
  push_cast
  linarith only [he]

/-- The bundle size 200*t/tagSlack pays 12*a*t bits and leaves
50*a bits per row; here e ≥ 2*a and t ≥ 1 already suffice. -/
theorem comparison_loss (he : 2*a ≤ e) (ht : 1 ≤ t)
    (hD : 100*((2*t:ℕ):ℝ) ≤ tagSlack*D) :
    (2:ℝ)^(12*a*t) * rowError D e ≤ 1 / (2:ℝ)^(50*a) := by
  unfold rowError
  rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0:ℝ) < 2),
    one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le one_le_two
  push_cast at hD ⊢
  have h1 := mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg e)
  have h2 := mul_le_mul_of_nonneg_left (show 2*(a:ℝ) ≤ e by exact_mod_cast he)
    (Nat.cast_nonneg t)
  have h3 : (a:ℝ) ≤ a*t := by exact_mod_cast Nat.le_mul_of_pos_right a ht
  linarith only [h1,h2,h3,Nat.cast_nonneg (α := ℝ) a]

theorem tag_room {a : ℕ} (ha : 80 ≤ a) (he : 6*a ≤ e) :
    2^a * (2^a + bundleCount a) + 1 ≤ 2^(e/2) := by
  have hD := (cutoff_fits ha).2
  have upper : 2^a + bundleCount a ≤ 2^(a+1) := by rw [pow_succ]; omega
  have h := Nat.mul_le_mul_left (2^a) upper
  rw [← pow_add] at h
  exact (Nat.succ_le_succ h).trans (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))

end PolylogExtractors.Mosaic

end

/-! ## The uniform law of the integer hit predicate -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic

variable {I J : Type} {e a s : ℕ}

theorem fine_law [Fintype J] (hs : 1 ≤ s) (ha : 80 ≤ a) (size : 3200*s ≤ 2^a)
    (hj : Fintype.card J = 2^a) (he : 2*a ≤ e) :
    RowLaw (fineHit (I := I) (J := J) a s) a (cutoff a) (bundleCount a) e (emptyRate a s)
      (1/2^(50*a)) := by
  have h := fine_calibration hs (by omega) size
  obtain ⟨large,odd,budget⟩ := cutoff_spec a
  refine ⟨by omega,hj,le_rfl,large,odd,h.positive,h.half,?_,cutoff_tail (by omega),
    comparison_loss he (by omega) budget⟩
  refine ⟨numerator a s,hitRate a s,fine_card hs (by omega) size,rfl,h.small.trans (by norm_num),
    ?_,?_⟩
  · rw [hj,Nat.cast_pow,Nat.cast_ofNat]
    exact h.upper
  rw [hj]
  exact h.eq

end PolylogExtractors.Mosaic

end

/-! ## The panel area and the numerical pivot budget -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {n a s h T e u : ℕ}

theorem Margins.pivots (g : Margins n a s T h) : pivotCount a h ≤ 2^a := by
  have hh := g.cap
  have hn := g.index.large
  exact g.names ((Nat.div_le_self h a).trans (hh.trans
    (Nat.pow_le_pow_right (by omega) (by decide))))

theorem pivot_area (ha : 80 ≤ a) (wide : 318*(a:ℝ) ≤ tagSlack*e)
    (hu : u ≤ 2^a) :
    2*a ≤ e ∧ u*bundleCount a ≤ 2^(2*a) ∧ 2*(u*bundleCount a) ≤ 2^(e/2) := by
  have f : tagSlack ≤ 1 := by unfold tagSlack; norm_num
  have big : 318*a ≤ e := by
    exact_mod_cast wide.trans (mul_le_of_le_one_left (Nat.cast_nonneg e) f)
  have size := Nat.mul_le_mul hu (cutoff_fits ha).2
  rw [← pow_add,← two_mul] at size
  refine ⟨by omega,size,(Nat.mul_le_mul_left 2 size).trans ?_⟩
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem pivot_spend (ha : 1 ≤ a) (hh : a ≤ h) :
    (2:ℝ)^(12*h) * ((2*(1/2^(50*a)))^pivotCount a h * 2) ≤ 1/2^(2*h) := by
  have c := pivot_counts ha hh
  have up := c.2
  rw [add_mul,one_mul] at up
  rw [← mul_div_assoc,mul_one,div_pow,← pow_mul,div_mul_eq_mul_div,
    ← mul_div_assoc,← pow_succ,← pow_add,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  apply pow_le_pow_right₀ one_le_two
  rw [mul_assoc]
  omega

end PolylogExtractors.Mosaic.Joint

end

/-! ## Selecting a half entirely among the active panel sites -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {I J B : Type} [Fintype B] {U : Finset I} {m : ℕ}
  {T : I → Finset B} {A : I → Finset J}

theorem choose_half (size : 100*(m:ℝ) ≤ tagSlack*Fintype.card B)
    (lo : ∀ i ∈ U, Fintype.card B ≤ (T i).card + m)
    (hi : ∀ i ∈ U, (A i).card ≤ m) :
    ∃ G : Finset (Slot I J B), G ⊆ slots U A T ∧ G ⊆ bundles J B U ∧
      G.card = ((slots U A T).card+1)/2 ∧
      (bundles J B U).card ≤ 3*G.card ∧ (bundles J B U).card = U.card * Fintype.card B := by
  let L := slots U (fun _ => (∅ : Finset J)) T
  have factor := three_masks size
  have big : (slots U A T).card ≤ 2*L.card := by
    unfold L
    rw [slots_card,slots_card,mul_sum]
    refine sum_le_sum fun i hi' => ?_
    rw [card_empty]
    have a := hi i hi'
    have b := lo i hi'
    omega
  obtain ⟨G,sub,card⟩ := exists_subset_card_eq
    (show ((slots U A T).card+1)/2 ≤ L.card by omega)
  have bound : U.card*Fintype.card B ≤ 3*G.card := by
    have a := spread_count lo A
    have b := Nat.mul_le_mul_left U.card factor
    rw [mul_left_comm U.card] at b
    omega
  have h : (bundles J B U).card = U.card * Fintype.card B := by
    simp only [bundles,slots_card,card_empty,zero_add,card_univ,sum_const,smul_eq_mul]
  exact ⟨G,sub.trans (slots_mono (Subset.refl _) (fun _ => empty_subset _) (fun _ => Subset.rfl)),
    sub.trans (slots_mono (Subset.refl _) (fun _ => Subset.rfl) (fun _ => subset_univ _)),
    card,h.trans_le bound,h⟩

theorem shared_panel {G : Finset (Slot I J B)} {Y : Type} {tag : Slot I J B → Y}
    (h : ∀ i j, tag i = tag j → i.2 = j.2)
    (sub : G ⊆ bundles J B U) (i : Slot I J B) (hi : i ∈ G)
    (j : Slot I J B) (hj : j ∈ slots U A T) (eq : tag j = tag i) :
    j ∈ bundles J B U := by
  refine mem_sigma.mpr ⟨(mem_sigma.mp hj).1,?_⟩
  rw [h _ _ eq]
  exact (mem_sigma.mp (sub hi)).2

end PolylogExtractors.Mosaic.Joint

end

/-! ## Reading an address mask on an arbitrary finite set of sites -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {X Y A D : Type}

/-- Extend to unused address tuples by zero. Only values determined by the
two address tuples can be masks. -/
theorem extend_mask (a : X → A) (b : Y → D) (F : X → Y → ℂ)
    (bounded : ∀ x y, ‖F x y‖ ≤ 1)
    (locality : ∀ x x' y y', a x = a x' → b y = b y' → F x y = F x' y') :
    ∃ M : A → D → ℂ, (∀ x y, M (a x) (b y) = F x y) ∧ (∀ i j, ‖M i j‖ ≤ 1) ∧
      ∀ i j, M i j ≠ 0 → ∃ x y, a x = i ∧ b y = j ∧ F x y ≠ 0 := by
  let R (i : A) (j : D) (z : X × Y) := a z.1 = i ∧ b z.2 = j
  let M (i : A) (j : D) :=
    if h : ∃ z, R i j z then F h.choose.1 h.choose.2 else 0
  have eq (x : X) (y : Y) : M (a x) (b y) = F x y := by
    have h : ∃ z, R (a x) (b y) z := ⟨(x,y),rfl,rfl⟩
    rw [show M (a x) (b y) = _ from dite_eq_left h]
    exact locality _ _ _ _ h.choose_spec.1 h.choose_spec.2
  refine ⟨M,eq,?_,?_⟩
  · intro i j
    unfold M
    split
    · exact bounded _ _
    simp
  intro i j h
  by_cases he : ∃ z, R i j z
  · refine ⟨he.choose.1,he.choose.2,he.choose_spec.1,he.choose_spec.2,?_⟩
    rwa [show M i j = _ from dite_eq_left he] at h
  exact False.elim (h (dite_eq_right he))

variable {κ : Type} {e f l : ℕ} {H J : Finset κ}

/-- No other site in `H` shares both the tag and summed address of `j`. -/
@[expose] def singleAt (tag : κ → Word (e/2)) (H : Finset κ)
    (a b : κ → Site e f l) (j : κ) :=
  ∀ k ∈ H, tag k = tag j → (a k).1 + (b k).1 = (a j).1 + (b j).1 → k = j

/-- Enumerate the labels on `H` by consecutive indices for the tag test. -/
@[expose] def renumber (H : Finset κ) (a : κ → Site e f l) : TagInput e f l H.card :=
  fun j => a (H.equivFin.symm j).val

/-- Address coordinates of the labels in the enumeration of `H`. -/
@[expose] def address (H : Finset κ) (a : κ → Site e f l) :=
  fun j => (renumber H a j).1

/-- Site tags in the same order as the renumbered labels of `H`. -/
@[expose] def restrictTag (H : Finset κ) (tag : κ → Word (e/2)) :=
  fun j => tag (H.equivFin.symm j).val

theorem address_eq {a b : κ → Site e f l} (h : address H a = address H b) :
    ∀ j ∈ H, (a j).1 = (b j).1 := by
  intro j hj
  simpa only [address,renumber,Equiv.symm_apply_apply] using congrFun h (H.equivFin ⟨j,hj⟩)

/-- Identify the chosen half with the actual sites it tests. -/
theorem number_half (hj : J ⊆ H) :
    ∃ G : Fin J.card ↪ Fin H.card,
      ∀ j ∈ J, ∃ u, (H.equivFin.symm (G u)).val = j := by
  let sub (j : J) : H := ⟨j.val,hj j.property⟩
  have inj : Function.Injective sub :=
    fun _ _ h => Subtype.ext (congrArg (fun i : H => i.val) h)
  refine ⟨⟨fun u => H.equivFin (sub (J.equivFin.symm u)),
    H.equivFin.injective.comp (inj.comp J.equivFin.symm.injective)⟩,
    fun j h => ⟨J.equivFin ⟨j,h⟩,?_⟩⟩
  simp [sub]

theorem count_single {G : Fin J.card ↪ Fin H.card}
    (cover : ∀ j ∈ J, ∃ u, (H.equivFin.symm (G u)).val = j)
    (tag : κ → Word (e/2)) (a b : κ → Site e f l) :
    (J.filter (singleAt tag H a b)).card ≤
      (univ.filter fun j => TagSingle (restrictTag H tag) (address H a +
        address H b) (G j)).card := by
  let F (j : Fin J.card) := (H.equivFin.symm (G j)).val
  apply le_trans _ (card_image_le (f := F))
  refine card_le_card fun j hj => ?_
  obtain ⟨hm,hs⟩ := mem_filter.mp hj
  obtain ⟨u,hu⟩ := cover j hm
  refine mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,?_⟩,hu⟩
  subst j
  intro k ht ha
  exact H.equivFin.symm.injective (Subtype.ext (hs _ (H.equivFin.symm k).property ht ha))

end PolylogExtractors.Mosaic.Joint

end
