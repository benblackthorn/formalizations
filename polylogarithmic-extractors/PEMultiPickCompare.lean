module

public import PEMultiPickFreeze
public import PEMultiPickRun
public import PEMultiPickStep

public section
noncomputable section

/-! # At each deletion freeze precisely the remaining panels -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Amplify Tower
variable {R I X : Type} [LinearOrder R] [Fintype X] {j e f l n : ℕ}

@[expose] def inside {A : Type} (u : R → A) (C : Finset R) := fun r : C => u r.val

@[expose] def checks (P : FoldLayout j e f l) (word : R → I)
    (row : R → Cuts.State (deg j)) (F : X → I → Word n) (p : X → ℝ) :
    Run R (Cuts.State (deg j)) X :=
  fun C x =>
    let v := panelView P (inside word C) (inside row C) F
    cellChecks (freeze p v (v x)) (cellView P (inside word C) F) x

end PolylogExtractors.Mosaic.Joint

end

/-! ## Testing the earliest occurrences of the distinct inputs -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {I A W : Type} [LinearOrder I] [Fintype I]

/-- The first occurrence of the value at position i. -/
@[expose] def leader (z : I → A) (i : I) : I :=
  (univ.filter fun j => z j = z i).min' ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem leader_eq (z : I → A) (i : I) : z (leader z i) = z i :=
  (mem_filter.mp (min'_mem (univ.filter fun j => z j = z i) ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)).2

theorem leader_le {z : I → A} {i j : I} (h : z j = z i) : leader z i ≤ j :=
  min'_le (univ.filter fun j => z j = z i) j (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem leader_congr {z : I → A} {i j : I} (h : z i = z j) :
    leader z i = leader z j :=
  le_antisymm (leader_le ((leader_eq z j).trans h.symm)) (leader_le ((leader_eq z i).trans h))

@[expose] def leaders (z : I → A) := univ.filter fun i => leader z i = i

theorem leader_mem (z : I → A) (i : I) : leader z i ∈ leaders z :=
  mem_filter.mpr ⟨mem_univ _,leader_congr (leader_eq z i)⟩

theorem leaders_inj (z : I → A) :
    Function.Injective (fun i : leaders z => z i.val) := by
  intro i j h
  exact Subtype.ext (((mem_filter.mp i.property).2.symm.trans (leader_congr h)).trans
    (mem_filter.mp j.property).2)

theorem leaders_all {z : I → A} : leaders z = univ ↔ Function.Injective z := by
  constructor
  · intro h i j he
    have mem (k : I) : k ∈ leaders z := h.symm ▸ mem_univ k
    exact ((mem_filter.mp (mem i)).2.symm.trans (leader_congr he)).trans (mem_filter.mp (mem j)).2
  intro h
  ext i
  simp [leaders,h (leader_eq z i)]

/-- A proposed representative contributes one minus its number of earlier
equal representatives. Any other index requires an earlier equal representative
with its prescribed answer. -/
@[expose] def predecessors (z : I → A) (w : I → W) (S : Finset I) (i : I) :=
  univ.filter fun j => j ∈ S ∧ j < i ∧ (i ∈ S ∨ w j = w i) ∧ z j = z i

@[expose] def factor (z : I → A) (w : I → W) (S : Finset I) (i : I) : ℂ :=
  if i ∈ S then 1 - ((predecessors z w S i).card : ℂ)
  else ((predecessors z w S i).card : ℂ)

@[expose] def partitionTest (z : I → A) (w : I → W) (S : Finset I) :=
  ∏ i, factor z w S i

variable {z : I → A} {w : I → W} {S : Finset I}

theorem nonzero_factor (h : partitionTest z w S ≠ 0) (i : I) : factor z w S i ≠ 0 :=
  fun he => h (prod_eq_zero (mem_univ i) he)

theorem all_leaders (h : partitionTest z w S ≠ 0) : leaders z ⊆ S := by
  intro i hi
  by_contra hn
  have ht : predecessors z w S i = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨_,hlt,_,he⟩ := (mem_filter.mp hj).2
    exact hlt.not_ge ((mem_filter.mp hi).2.symm.trans_le (leader_le he))
  exact nonzero_factor h i (by simp [factor,hn,ht])

theorem only_leaders (h : partitionTest z w S ≠ 0) : S = leaders z := by
  refine Subset.antisymm ?_ (all_leaders h)
  by_contra hn
  obtain ⟨i,hi,hmin⟩ := exists_min_image (S \ leaders z) id
    (sdiff_nonempty.mpr hn)
  obtain ⟨hs,he⟩ := mem_sdiff.mp hi
  have ht : leader z i < i := lt_of_le_of_ne (leader_le rfl)
    (fun eq => he (mem_filter.mpr ⟨mem_univ _,eq⟩))
  have hp : predecessors z w S i = {leader z i} := by
    ext j
    rw [mem_singleton]
    constructor
    · intro hj
      obtain ⟨hj',hlt,_,eq⟩ := (mem_filter.mp hj).2
      have hjl : j ∈ leaders z := by
        by_contra hjn
        exact hlt.not_ge (hmin j (mem_sdiff.mpr ⟨hj',hjn⟩))
      exact (mem_filter.mp hjl).2.symm.trans (leader_congr eq)
    rintro rfl
    exact mem_filter.mpr ⟨mem_univ _,all_leaders h (leader_mem z i),ht,
      Or.inl hs,leader_eq z i⟩
  exact nonzero_factor h i (by simp [factor,hs,hp])

end PolylogExtractors.Mosaic.Joint

end

/-! ## Reducing prescribed answers to pairwise distinct inputs -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {I A W : Type} [LinearOrder I] [Fintype I]

theorem factor_leaders (z : I → A) (w : I → W) (i : I) :
    factor z w (leaders z) i = (if w (leader z i) = w i then 1 else 0) := by
  have eq : predecessors z w (leaders z) i =
      if i ∉ leaders z ∧ w (leader z i) = w i then {leader z i} else ∅ := by
    ext j
    have mem {b : Prop} [Decidable b] :
        j ∈ (if b then ({leader z i} : Finset I) else ∅) ↔ b ∧ j = leader z i := by
      by_cases h : b <;> simp [h]
    rw [mem]
    constructor
    · intro h
      obtain ⟨hj,lt,hw,he⟩ := (mem_filter.mp h).2
      have hj' := (mem_filter.mp hj).2.symm.trans (leader_congr he)
      have hn : i ∉ leaders z := fun hi =>
        lt.ne (hj'.trans (mem_filter.mp hi).2)
      exact ⟨⟨hn,hj' ▸ hw.resolve_left hn⟩,hj'⟩
    rintro ⟨⟨hn,hw⟩,rfl⟩
    have lt : leader z i < i := lt_of_le_of_ne (leader_le rfl)
      (fun h => hn (mem_filter.mpr ⟨mem_univ _,h⟩))
    exact mem_filter.mpr ⟨mem_univ _,leader_mem z i,lt,Or.inr hw,leader_eq z i⟩
  by_cases hi : i ∈ leaders z
  · simp [factor,eq,hi,(mem_filter.mp hi).2]
  by_cases h : w (leader z i) = w i <;> simp [factor,eq,hi,h]

theorem test_leaders (z : I → A) (w : I → W) :
    partitionTest z w (leaders z) = if ∀ i, w (leader z i) = w i then 1 else 0 := by
  simp only [partitionTest,factor_leaders,prod_boole,mem_univ,true_implies]

theorem test_distinct (z : I → A) (w : I → W) :
    partitionTest z w univ = if Function.Injective z then 1 else 0 := by
  by_cases h : Function.Injective z
  · have ht := test_leaders z w
    rw [leaders_all.mpr h] at ht
    have self (i : I) := h (leader_eq z i)
    simpa [h,self] using ht
  rw [ite_eq_right h]
  exact Classical.byContradiction fun hn => h (leaders_all.mp (only_leaders hn).symm)

theorem partition_sum (z : I → A) (w : I → W) (σ : A → W)
    (M : Finset I → ℂ)
    (exact_on : ∀ S : Finset I, Function.Injective (fun i : S => z i.val) →
      M S = if ∀ i : S, σ (z i.val) = w i.val then 1 else 0) :
    (∑ S, partitionTest z w S * M S) = if ∀ i, σ (z i) = w i then 1 else 0 := by
  rw [Fintype.sum_eq_single (leaders z),test_leaders,exact_on _ (leaders_inj z)]
  · by_cases h : ∀ i, σ (z i) = w i
    · have hw (i : I) : w (leader z i) = w i := by rw [← h,leader_eq z i,h]
      simp [h,hw]
    have bad : (∀ i, w (leader z i) = w i) →
        ¬ ∀ i : leaders z, σ (z i.val) = w i.val := by
      intro ht ha
      apply h
      intro i
      simpa only [leader_eq,ht] using ha ⟨leader z i,leader_mem z i⟩
    rw [ite_eq_right h]
    split
    · next h' => rw [ite_eq_right (bad h'),mul_zero]
    rw [zero_mul]
  intro S hs
  have hz : partitionTest z w S = 0 := Classical.byContradiction (fun hn => hs (only_leaders hn))
  rw [hz,zero_mul]

end PolylogExtractors.Mosaic.Joint

end

/-! ## Signed expansion into at most T^T simultaneous equality tests -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {I A W : Type} [LinearOrder I]

@[expose] def multiplier (w : I → W) (S : Finset I) (i j : I) : ℂ :=
  if i ∈ S then (if j = i then 1 else 0) - (if j ∈ S ∧ j < i then 1 else 0)
  else (if j ∈ S ∧ j < i ∧ w j = w i then 1 else 0)

theorem multiplier_norm (w : I → W) (S : Finset I) (i j : I) :
    ‖multiplier w S i j‖ ≤ 1 := by
  unfold multiplier
  split_ifs <;> simp

variable [Fintype I]

theorem factor_eq (z : I → A) (w : I → W) (S : Finset I) (i : I) :
    factor z w S i = ∑ j, multiplier w S i j * (if z j = z i then 1 else 0) := by
  have hc : ((predecessors z w S i).card : ℂ) =
      ∑ j, if j ∈ S ∧ j < i ∧ (i ∈ S ∨ w j = w i) ∧ z j = z i then 1 else 0 :=
    (sum_boole _ _).symm
  rw [factor,hc]
  by_cases hi : i ∈ S
  · simp only [multiplier,ite_eq_left hi,sub_mul,sum_sub_distrib]
    have he : (∑ j : I, (if j = i then (1:ℂ) else 0) * (if z j = z i then 1 else 0)) = 1 := by
      rw [Fintype.sum_eq_single i]
      · simp
      exact fun j hj => by simp [hj]
    rw [he]
    refine congrArg ((1:ℂ) - ·) (sum_congr rfl fun j _ => ?_)
    by_cases hj : j ∈ S <;> by_cases hlt : j < i <;> simp [hi,hj,hlt]
  simp only [multiplier,ite_eq_right hi]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ S <;> by_cases hlt : j < i <;> by_cases he : w j = w i <;>
    simp [hi,hj,hlt,he]

@[expose] def patternSign (w : I → W) (S : Finset I) (t : I → I) :=
  ∏ i, multiplier w S i (t i)

theorem patternSign_norm (w : I → W) (S : Finset I) (t : I → I) : ‖patternSign w S t‖ ≤ 1 := by
  rw [patternSign,norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => multiplier_norm ..)

/-- Only one simultaneous equality test is needed for each choice of predecessors. -/
theorem partition_expand (z : I → A) (w : I → W) (S : Finset I) :
    partitionTest z w S =
      ∑ t : I → I, patternSign w S t * (if ∀ i, z (t i) = z i then 1 else 0) := by
  unfold partitionTest
  simp_rw [factor_eq]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [prod_mul_distrib,Fintype.prod_boole,patternSign]

end PolylogExtractors.Mosaic.Joint

end

/-! ## Equality on the large atoms of one marginal -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {X Y A : Type} [Fintype X] [Fintype Y] [Fintype A]
  {p : X → ℝ} {q : Y → ℝ} {h : ℕ}

@[expose] def atoms (p : X → ℝ) (f : X → A) (h : ℕ) :=
  univ.filter fun i => 1 / (2:ℝ)^h ≤ marginalLaw p f i

theorem atoms_card (hp : Source p 0) (f : X → A) (h : ℕ) :
    (atoms p f h).card ≤ 2^h := by
  have ht : ∑ i, marginalLaw p f i = 1 := by
    unfold marginalLaw
    rw [sum_comm]
    refine Eq.trans (sum_congr rfl ?_) hp.2.1
    intro x _
    rw [sum_eq_single_of_mem (f x) (mem_univ _),ite_eq_left rfl]
    exact fun j _ hj => ite_eq_right hj.symm
  have ha : ((atoms p f h).card : ℝ) * (1/(2:ℝ)^h) ≤ 1 := by
    rw [← nsmul_eq_mul,← sum_const]
    exact (sum_le_sum (fun i hi => (mem_filter.mp hi).2)).trans
      ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
        sum_nonneg fun x _ => ite_nonneg (hp.1 x) le_rfl)).trans_eq ht)
  rw [← mul_div_assoc,mul_one,div_le_one₀ (by positivity)] at ha
  exact_mod_cast ha

/-- The equality test compares the two labels only at likely left values. -/
@[expose] def sameAt (p : X → ℝ) (f : X → A) (g : Y → A) (h : ℕ) (x : X) (y : Y) :=
  f x = g y ∧ g y ∈ atoms p f h

theorem same_price (hp : Source p 0) (f : X → A) (g : Y → A) (h : ℕ) :
    Price h (fun x y => if sameAt p f g h x y then 1 else 0) := by
  let T (i : A) (x : X) (y : Y) :=
    (if f x = i then (1:ℂ) else 0) * (if g y = i then 1 else 0)
  have eq : (fun x y => if sameAt p f g h x y then (1:ℂ) else 0) =
      fun x y => ∑ i ∈ atoms p f h, T i x y := by
    funext x y
    by_cases hy : g y ∈ atoms p f h
    · rw [sum_eq_single_of_mem (g y) hy]
      · simp [T,sameAt,hy]
      intro i _ hi
      simp [T,hi.symm]
    rw [sum_eq_zero]
    · simp [sameAt,hy]
    intro i hi
    have he : g y ≠ i := fun e => hy (e.symm ▸ hi)
    simp [T,he]
  rw [eq]
  exact Price.sum _ T (atoms_card hp f h) (L := 0) fun _ _ => Price.sep _ _

theorem same_error (hq : Source q 0) (f : X → A) (g : Y → A) (h : ℕ) :
    chance p q (fun x y => ¬ (sameAt p f g h x y ↔ f x = g y)) ≤ 1/(2:ℝ)^h := by
  unfold chance
  simp only [mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ y, q y * (1/(2:ℝ)^h) := by
      refine sum_le_sum fun y _ => ?_
      by_cases hy : g y ∈ atoms p f h
      · simpa [sameAt,hy] using mul_nonneg (hq.1 y) (by positivity : (0:ℝ) ≤ 1/2^h)
      have ht : marginalLaw p f (g y) ≤ 1/(2:ℝ)^h := le_of_not_ge
        (fun e => hy (mem_filter.mpr ⟨mem_univ _,e⟩))
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ht (hq.1 y))
      rw [marginalLaw,mul_sum]
      refine sum_congr rfl fun x _ => ?_
      by_cases he : f x = g y <;> simp [sameAt,hy,he,mul_comm]
    _ = _ := by rw [← sum_mul,hq.2.1,one_mul]

end PolylogExtractors.Mosaic.Joint

end

/-! ## Testing all equality patterns on one product law -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {X Y I A W : Type} [LinearOrder I] [Fintype I]
  [Fintype X] [Fintype Y] [Fintype A] [AddCommGroup A]
  {p : X → ℝ} {q : Y → ℝ} {a h : ℕ}

@[expose] def leftDiff (f : X → I → A) (t : I → I) (x : X) (i : I) :=
  f x (t i) - f x i

@[expose] def rightDiff (g : Y → I → A) (t : I → I) (y : Y) (i : I) :=
  g y i - g y (t i)

omit [Fintype X] [Fintype Y] [Fintype I] [Fintype A] [LinearOrder I] in
theorem diff_eq (f : X → I → A) (g : Y → I → A) (x : X) (y : Y) (t : I → I) :
    leftDiff f t x = rightDiff g t y ↔ ∀ i, (f x + g y) (t i) = (f x + g y) i := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  simp only [leftDiff,rightDiff,Pi.add_apply,sub_eq_sub_iff_add_eq_add]
  rw [add_comm (g y i) (f x i)]

@[expose] def mismatch (p : X → ℝ) (f : X → I → A) (g : Y → I → A)
    (h : ℕ) (x : X) (y : Y) :=
  ∃ t : I → I, ¬ (sameAt p (leftDiff f t) (rightDiff g t) h x y ↔
    leftDiff f t x = rightDiff g t y)

theorem mismatch_bound (hp : Source p 0) (hq : Source q 0) (f : X → I → A) (g : Y → I → A)
    (h : ℕ) (hi : Fintype.card (I → I) ≤ 2^a) :
    chance p q (mismatch p f g h) ≤ (2:ℝ)^a * (1/2^h) := by
  let E (t : I → I) (x : X) (y : Y) := ¬ (sameAt p (leftDiff f t) (rightDiff g t) h x y ↔
    leftDiff f t x = rightDiff g t y)
  have u := chance_family hp hq (F := E) (S := univ) (b := 1/2^h)
    (fun t _ => same_error hq (leftDiff f t) (rightDiff g t) h)
  rw [card_univ] at u
  exact (chance_mono hp hq (D := mismatch p f g h) (fun _ _ ⟨t,e⟩ =>
    ⟨t,mem_univ _,e⟩)).trans (u.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)))

@[expose] def compareTest (p : X → ℝ) (f : X → I → A) (g : Y → I → A)
    (h : ℕ) (w : I → W) (S : Finset I) (x : X) (y : Y) :=
  ∑ t : I → I, patternSign w S t * (if sameAt p (leftDiff f t) (rightDiff g t) h x y then 1 else 0)

omit [Fintype Y] in
theorem compare_exact {f : X → I → A} {g : Y → I → A} {x : X} {y : Y}
    (hm : ¬ mismatch p f g h x y) (w : I → W) (S : Finset I) :
    compareTest p f g h w S x y = partitionTest (f x + g y) w S := by
  rw [partition_expand]
  refine sum_congr rfl fun t _ => ?_
  have eq : sameAt p (leftDiff f t) (rightDiff g t) h x y ↔
      leftDiff f t x = rightDiff g t y := Classical.byContradiction (fun e => hm ⟨t,e⟩)
  rw [eq,diff_eq]
  split_ifs <;> rfl

theorem compare_price (hp : Source p 0) (f : X → I → A) (g : Y → I → A)
    (h : ℕ) (w : I → W) (S : Finset I) (hi : Fintype.card (I → I) ≤ 2^a) :
    Price (a+h) (compareTest p f g h w S) := by
  refine Price.sum (univ : Finset (I → I)) (fun t x y => patternSign w S t *
    (if sameAt p (leftDiff f t) (rightDiff g t) h x y then 1 else 0))
    ((card_univ).trans_le hi) ?_
  intro t _
  simpa only [zero_add] using
    (Price.const (patternSign w S t)).mul (same_price hp (leftDiff f t) (rightDiff g t) h)

end PolylogExtractors.Mosaic.Joint

end
