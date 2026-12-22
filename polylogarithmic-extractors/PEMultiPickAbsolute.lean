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

/-- Restrict a row assignment to indices in the active set `C`. -/
@[expose] def inside {A : Type} (u : R → A) (C : Finset R) := fun r : C => u r.val

/-- Test cell marginals after fixing the panel labels of the active rows. -/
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

/-- First index of each distinct value taken by `z`. -/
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

/-- Count admissible predecessors, subtracting the count from one for proposed representatives. -/
@[expose] def factor (z : I → A) (w : I → W) (S : Finset I) (i : I) : ℂ :=
  if i ∈ S then 1 - ((predecessors z w S i).card : ℂ)
  else ((predecessors z w S i).card : ℂ)

/-- Indicator that `S` lists first occurrences and `w` is constant on fibers of `z`. -/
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

/-- Signed coefficient of the equality `z j = z i` in the local factor. -/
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

/-- Coefficient for the simultaneous comparisons prescribed by `t` in the partition expansion. -/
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

/-- Values of `f` having marginal mass at least 2⁻ʰ under `p`. -/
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

/-- Left label at `t i` minus that at `i`, for comparing sums. -/
@[expose] def leftDiff (f : X → I → A) (t : I → I) (x : X) (i : I) :=
  f x (t i) - f x i

/-- Right label at `i` minus that at `t i`, reversing the left subtraction. -/
@[expose] def rightDiff (g : Y → I → A) (t : I → I) (y : Y) (i : I) :=
  g y i - g y (t i)

omit [Fintype X] [Fintype Y] [Fintype I] [Fintype A] [LinearOrder I] in
theorem diff_eq (f : X → I → A) (g : Y → I → A) (x : X) (y : Y) (t : I → I) :
    leftDiff f t x = rightDiff g t y ↔ ∀ i, (f x + g y) (t i) = (f x + g y) i := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  simp only [leftDiff,rightDiff,Pi.add_apply,sub_eq_sub_iff_add_eq_add]
  rw [add_comm (g y i) (f x i)]

/-- Some equality of difference vectors is missed by restricting to heavy left atoms. -/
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

/-- Signed approximation to the partition test using only heavy left difference vectors. -/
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

/-! # Restriction to pairwise distinct sums in a correlation estimate -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {X Y : Type} [Fintype X] [Fintype Y] {F : X → Y → ℂ} {b : ℝ}

theorem against.sum_bound {K : Type} [Fintype K] (c : K → ℂ)
    (G : K → X → Y → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1) (hg : ∀ i, against (G i) b) :
    against (fun x y => ∑ i, c i * G i x y) (Fintype.card K * b) := by
  intro u v hu hv
  have eq : ∑ x, ∑ y, (∑ i, c i * G i x y) * u x * v y =
      ∑ i, c i * ∑ x, ∑ y, G i x y * u x * v y := by
    simp only [sum_mul,mul_sum,mul_assoc]
    rw [sum_comm (s := (univ : Finset K))]
    exact sum_congr rfl fun x _ => sum_comm
  rw [eq]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : K, b := by
      refine sum_le_sum fun i _ => ?_
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hc i)).trans (hg i u v hu hv)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

variable {I A : Type} [Fintype I] [LinearOrder I] [Fintype A] [AddCommGroup A]

/-- The distinctness test costs at most one equality comparison per function
from the set of positions to itself. -/
theorem against.distinct (h : against F b) (f : X → I → A) (g : Y → I → A) :
    against (fun x y => F x y * (if Function.Injective (f x + g y) then 1 else 0))
      (Fintype.card (I → I) * b) := by
  let w : I → Unit := fun _ => ()
  let G (t : I → I) (x : X) (y : Y) :=
    F x y * (@ite ℂ (leftDiff f t x = rightDiff g t y) (propDecidable _) 1 0)
  have he (x : X) (y : Y) : F x y * (if Function.Injective (f x + g y) then 1 else 0) =
      ∑ t, patternSign w univ t * G t x y := by
    rw [← test_distinct _ w,partition_expand,mul_sum]
    refine sum_congr rfl fun t _ => ?_
    unfold G
    rw [diff_eq]
    split_ifs <;> ac_rfl
  simp_rw [he]
  exact sum_bound (patternSign w univ) G (patternSign_norm w univ) fun t =>
    h.diagonal (leftDiff f t) (rightDiff g t)

end PolylogExtractors.Mosaic.Joint

end

/-! ## Real parity comparisons, with a distinct-sums restriction -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {X Y I A L : Type} [Fintype X] [Fintype Y] [Fintype I]
  [AddCommGroup A]
  {p : X → ℝ} {q : Y → ℝ} {S : Finset X} {T : Finset Y}
  {f : X → I → A} {g : Y → I → A}

/-- Product weight restricted to the rectangle and pairs with distinct summed labels. -/
@[expose] def sectionWeight (p : X → ℝ) (q : Y → ℝ) (S : Finset X) (T : Finset Y)
    (f : X → I → A) (g : Y → I → A) (z : X × Y) : ℝ :=
  if z.1 ∈ S ∧ z.2 ∈ T ∧ Function.Injective (f z.1 + g z.2) then p z.1 * q z.2 else 0

theorem probe [LinearOrder I] [Fintype A] [Fintype L] {b : ℝ}
    {F : X → Y → ℂ} (h : against (boxTable p q S T F) b)
    (u : X → L) (v : Y → L) (M : X × Y → Prop) (P : X × Y → ℝ)
    (data : ∀ x y, F x y = if M (x,y) then (P (x,y) : ℂ) else 0) :
    |∑ z, (if M z ∧ u z.1 = v z.2 then sectionWeight p q S T f g z else 0) * P z| ≤
      Fintype.card (I → I) * b := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,Fintype.sum_prod_type]
  refine le_trans (le_of_eq (congrArg norm ?_)) (((h.diagonal u v).distinct f g).total)
  simp only [Complex.ofReal_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [boxTable,data]
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ T <;> simp [sectionWeight,hx,hy]
  by_cases he : u x = v y <;> by_cases hm : M (x,y) <;>
    by_cases hd : Function.Injective (f x + g y) <;> simp [he,hm,hd]

end PolylogExtractors.Mosaic.Joint

end

/-! ## Cell characters after freezing the shifts -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic
open Amplify
local notation "𝔽" => ZMod 2

variable {I X Y : Type} [LinearOrder I] [Fintype I] [Fintype X] [Fintype Y]
    {e f l d : ℕ} {p : X → ℝ} {q : Y → ℝ}

/-- A nontrivial character stays nontrivial on a surjective output window. -/
private theorem pull_nonzero {π : Word f →ₗ[𝔽] Word d}
    (onto : Function.Surjective π) {r : Word d} (h : r ≠ 0) :
    (Flat.linear r).comp π ≠ 0 := by
  intro eq
  have z : Flat.linear r = 0 := by
    apply LinearMap.ext
    intro x
    obtain ⟨u,rfl⟩ := onto x
    exact LinearMap.congr_fun eq u
  apply h
  rw [← Flat.coords_linear r, z]
  rfl

/-- Shifts fixed by the bundle transcript can be placed in the bins,
so it suffices to bound characters on the unshifted cell outputs. -/
theorem cell_parity {mul : Word f → Word f → Word f} {c : Word (e/2) → Word e → Word f}
    (hc : TagCorrelation l mul c) (tag : I ↪ Word (e/2)) (room : Fintype.card I + 1 ≤ 2^(e/2))
    (he : e ≤ 2*f*l) {π : Word f →ₗ[𝔽] Word d} (onto : Function.Surjective π)
    (a : X → I → Site e f l) (b : Y → I → Site e f l)
    (hp : Source p 0) (hq : Source q 0) (t : ℕ) :
    pairedParity p q (cellChecks p a) (cellChecks q b)
      (fun i x y => π (taggedProduct mul c (tag i) (a x i + b y i))) t (rowError 1 e) := by
  intro P Q _ _ U hu pos r hr
  obtain ⟨G,path,sub,eq⟩ := half_path hu
  have u := card_le_univ U
  have v := card_pos.mpr pos
  have hg : 1 ≤ G.card := by omega
  have hg' : 2*G.card ≤ 2^(e/2) := by omega
  let β (i : I) := (Flat.linear (r i)).comp π
  have nz (i : I) (hi : i ∈ U) : β i ≠ 0 := pull_nonzero onto (hr i hi)
  have loss : 25*((G.card:ℝ)-G.card) ≤ tagSlack*G.card := by
    rw [sub_self, mul_zero]
    exact mul_nonneg slack_nn (Nat.cast_nonneg G.card)
  have bound := sites hc hg eq hg' sub le_rfl (Subset.refl G) (by omega) he loss
    tag β nz a b hp hq (crossing_cell_caps a hp path) (crossing_cell_caps b hq path)
  refine le_trans ?_ (bound.trans (tag_to_rows (by rw [mul_one]; omega)))
  refine le_of_eq (congrArg abs ?_)
  have swap (i : I) (w : Word f) : phase (r i) (π w) = sign (β i w = 0) :=
    Fourier.swap _ _
  simp only [onBox, crossing, sum_filter, ite_and, ite_sum_zero, swap]

end PolylogExtractors.Mosaic

end

/-! ## A parity comparison after freezing the bundle readings -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
local notation "𝔽" => ZMod 2

variable {κ X Y : Type} [LinearOrder κ] [Fintype X] [Fintype Y] {e f l d : ℕ}
  {p : X → ℝ} {q : Y → ℝ} {P Q H G : Finset κ}
  {mul : Word f → Word f → Word f} {c : Word (e/2) → Word e → Word f}
  {π : Word f →ₗ[𝔽] Word d}

/-- Projected tagged product of the two site labels added at position `i`. -/
@[expose] def read (mul : Word f → Word f → Word f) (c : Word (e/2) → Word e → Word f)
    (π : Word f →ₗ[𝔽] Word d) (tag : κ → Word (e/2))
    (a : X → κ → Site e f l) (b : Y → κ → Site e f l)
    (i : κ) (z : X × Y) :=
  π (taggedProduct mul c (tag i) (a z.1 i + b z.2 i))

theorem parity_box (hc : MaskTagCorrelation l mul c) (onto : Function.Surjective π)
    (nonempty : H.Nonempty) (path : G ⊆ P ∨ G ⊆ Q)
    (half : G.card = (H.card+1)/2) (hw : H.card+1 ≤ 2^(e/2))
    (sub : G ⊆ H) (he : e ≤ 2*f*l) (tag : κ → Word (e/2))
    (a : X → κ → Site e f l) (b : Y → κ → Site e f l)
    (hp : Source p 0) (hq : Source q 0) (M : X × Y → Prop)
    (same : ∀ x x' y y',
      (∀ j ∈ H, (a x j).1 = (a x' j).1) → (∀ j ∈ H, (b y j).1 = (b y' j).1) →
        (M (x,y) ↔ M (x',y')))
    (many : ∀ x y, M (x,y) → G.card ≤ 100 * (G.filter (singleAt tag H (a x) (b y))).card)
    (r : κ → Word d) (hr : ∀ i ∈ H, r i ≠ 0) :
    against (boxTable p q (crossing (cellChecks p a) P Q) (crossing (cellChecks q b) P Q)
      (fun x y => if M (x,y) then
        (((∏ i ∈ H, phase (r i) (read mul c π tag a b i (x,y))) : ℝ) : ℂ) else 0))
      (tagError G.card e) := by
  let β (i : κ) := (Flat.linear (r i)).comp π
  let mask (x : X) (y : Y) := if M (x,y) then (1:ℂ) else 0
  have hh := card_pos.mpr nonempty
  have eq (x : X) (y : Y) (i : κ) : phase (r i) (read mul c π tag a b i (x,y)) =
      sign (β i (taggedProduct mul c (tag i) (a x i + b y i)) = 0) := Fourier.swap _ _
  have h := mask_sites hc (by omega : 1 ≤ G.card) half (by omega) sub (Subset.refl G)
    (by omega) he tag β (fun i hi => pull_nonzero onto (hr i hi)) a b hp hq
    (crossing_cell_caps a hp path) (crossing_cell_caps b hq path) mask
    (fun x y => by unfold mask; split <;> simp)
    (fun x x' y y' ha hb => by simp only [mask,same x x' y y' ha hb])
    (fun x y h => many _ _ (by by_contra hn; exact h (ite_eq_right hn)))
  refine Eq.mp (congrArg (fun F => against (boxTable p q _ _ F) (tagError G.card e)) ?_) h
  funext x y
  by_cases hm : M (x,y)
  · simp only [mask,hm,↓reduceIte,one_mul,Complex.ofReal_prod,eq]
    refine prod_congr rfl fun j _ => ?_
    unfold sign
    split_ifs <;> simp
  simp [mask,hm]

end PolylogExtractors.Mosaic.Joint

end

/-! ## Collisions between two paths with distinct tags on each -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {I K : Type} [DecidableEq I] {G H P Q V : Finset I} {tag : I → K}

/-- The candidate for a collision at a site of the chosen path.
This choice depends only on tags. -/
@[expose] def partner (tag : I → K) (H : Finset I) (i : I) :=
  if h : ∃ j ∈ H, j ≠ i ∧ tag j = tag i then h.choose else i

theorem partner_spec {i j : I} (hp : Set.InjOn tag ↑P) (hq : Set.InjOn tag ↑Q)
    (hi : i ∈ P) (sub : H ⊆ P ∪ Q)
    (hj : j ∈ H) (ne : j ≠ i) (eq : tag j = tag i) :
    partner tag H i = j := by
  have inj (k : I) (hk : k ∈ H) (hne : k ≠ i) (he : tag k = tag i) : k ∈ Q :=
    (mem_union.mp (sub hk)).resolve_left fun h => hne (hp h hi he)
  have h : ∃ j ∈ H, j ≠ i ∧ tag j = tag i := ⟨j,hj,ne,eq⟩
  rw [partner,dite_eq_left h]
  exact hq (inj h.choose h.choose_spec.1 h.choose_spec.2.1 h.choose_spec.2.2)
    (inj j hj ne eq) (h.choose_spec.2.2.trans eq.symm)

/-- Each certified collision gives two different discounted sites. -/
theorem double_witness (inj : Set.InjOn tag ↑V) (sub : V ⊆ H)
    (hits : ∀ i ∈ V, partner tag H i ∈ H ∧ partner tag H i ≠ i ∧
      tag (partner tag H i) = tag i) :
    V ∪ V.image (partner tag H) ⊆ H ∧ (V ∪ V.image (partner tag H)).card = 2*V.card := by
  have hd : Disjoint V (V.image (partner tag H)) := by
    apply disjoint_left.mpr
    intro j hj h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (hits i hi).2.1 (inj hj hi (hits i hi).2.2)
  have ht : Set.InjOn (partner tag H) ↑V := by
    intro i hi j hj he
    apply inj hi hj
    rw [← (hits i hi).2.2,he,(hits j hj).2.2]
  refine ⟨union_subset sub ?_,?_⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact (hits i hi).1
  rw [card_union_of_disjoint hd,card_image_of_injOn ht,two_mul]

theorem discount_mul {A : ℝ} {D : I → ℝ} (ha : 1 ≤ A)
    (low : ∀ i, (A⁻¹)^30 ≤ D i) (half : H.card ≤ 2*G.card)
    (sub : V ⊆ H) (many : 198*G.card ≤ 100*V.card)
    (rare : ∀ i ∈ V, A⁻¹ ≤ D i) :
    (A⁻¹)^(3*G.card) ≤ ∏ i ∈ H, D i := by
  have pos := zero_lt_one.trans_le ha
  have le : 30*(H\V).card + V.card ≤ 3*G.card := by
    rw [card_sdiff_of_subset sub]
    have := card_le_card sub
    omega
  refine (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ ha) le).trans ?_
  rw [pow_add,pow_mul,← prod_sdiff sub]
  have hd (i : I) := (by positivity : (0:ℝ) ≤ (A⁻¹)^30).trans (low i)
  refine mul_le_mul ?_ ?_ (by positivity) (prod_nonneg fun i _ => hd i)
  · rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => low i)
  rw [← prod_const]
  exact prod_le_prod₀ (fun _ _ => by positivity) rare

end PolylogExtractors.Mosaic.Joint

end

/-! ## The address test and its witnesses -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {I X Y : Type} [DecidableEq I] {G H P Q V : Finset I} {e f l : ℕ}
  {tag : I → Word (e/2)} {a : X → I → Site e f l} {b : Y → I → Site e f l}

/-- Many sites in the chosen half have no partner with the same summed address. -/
@[expose] def loose (G H : Finset I) (tag : I → Word (e/2))
    (a : X → I → Site e f l) (b : Y → I → Site e f l) (z : X × Y) :=
  singleEnough tag H G a b z.1 z.2

/-- A subset `V` covering ≥99% of `G`, with alternative tag matches in `H`. -/
@[expose] def candidates (tag : I → Word (e/2)) (G H V : Finset I) :=
  V ⊆ G ∧ 99*G.card ≤ 100*V.card ∧
  ∀ i ∈ V, partner tag H i ∈ H ∧ partner tag H i ≠ i ∧ tag (partner tag H i) = tag i

/-- At every site in `V`, the summed address matches its partner's. -/
@[expose] def meets (tag : I → Word (e/2)) (H V : Finset I)
    (a b : I → Site e f l) :=
  ∀ i ∈ V, (a (partner tag H i)).1 + (b (partner tag H i)).1 = (a i).1 + (b i).1

theorem not_loose (hp : Set.InjOn tag ↑P) (hq : Set.InjOn tag ↑Q)
    (hp' : G ⊆ P) (sub : H ⊆ P ∪ Q)
    {z : X × Y} (bad : ¬ loose G H tag a b z) :
    ∃ V ∈ G.powerset, candidates tag G H V ∧ meets tag H V (a z.1) (b z.2) := by
  let F := singleAt tag H (a z.1) (b z.2)
  let V := G.filter fun i => ¬ F i
  have hv : V ⊆ G := filter_subset _ _
  have large : 99*G.card ≤ 100*V.card := by
    have h : ¬ G.card ≤ 100*(G.filter F).card := bad
    have hc : (G.filter F).card + V.card = G.card := card_filter_add_card_filter_not F
    omega
  have h (i : I) (hi : i ∈ V) : partner tag H i ∈ H ∧ partner tag H i ≠ i ∧
      tag (partner tag H i) = tag i ∧
      (a z.1 (partner tag H i)).1 + (b z.2 (partner tag H i)).1 =
        (a z.1 i).1 + (b z.2 i).1 := by
    have hn := (mem_filter.mp hi).2
    unfold F singleAt at hn
    push Not at hn
    obtain ⟨j,hj,he,eq,ne⟩ := hn
    rw [partner_spec hp hq (hp' (hv hi)) sub hj ne he]
    exact ⟨hj,ne,he,eq⟩
  refine ⟨V,mem_powerset.mpr hv,⟨hv,large,?_⟩,fun i hi => (h i hi).2.2.2⟩
  exact fun i hi => ⟨(h i hi).1,(h i hi).2.1,(h i hi).2.2.1⟩

end PolylogExtractors.Mosaic.Joint

end

/-! # Every collision witness uses one equality of separate labels -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {I X Y : Type} [DecidableEq I] {G H P Q V : Finset I} {e f l : ℕ}
  {tag : I → Word (e/2)} {a : X → I → Site e f l} {b : Y → I → Site e f l}

/-- Left address at the partner minus the original address, restricted to `V`. -/
@[expose] def difLeft (tag : I → Word (e/2)) (H V : Finset I)
    (a : X → I → Site e f l) (x : X) (i : V) :=
  (a x (partner tag H i.val)).1 - (a x i.val).1

/-- Original right address minus the partner's address, restricted to `V`. -/
@[expose] def difRight (tag : I → Word (e/2)) (H V : Finset I)
    (b : Y → I → Site e f l) (y : Y) (i : V) :=
  (b y i.val).1 - (b y (partner tag H i.val)).1

theorem meets_eq {x : X} {y : Y} :
    difLeft tag H V a x = difRight tag H V b y ↔ meets tag H V (a x) (b y) := by
  simp only [funext_iff,difLeft,difRight,sub_eq_sub_iff_add_eq_add,Subtype.forall,meets]
  exact forall_congr' fun i => forall_congr' fun _ => by rw [add_comm (b y i).1 (a x i).1]

/-- Weight of a pair when `V` witnesses the required same-tag address matches. -/
@[expose] def witnessMass (tag : I → Word (e/2)) (G H : Finset I)
    (a : X → I → Site e f l) (b : Y → I → Site e f l)
    (p : X × Y → ℝ) (V : Finset I) (z : X × Y) :=
  if candidates tag G H V ∧ meets tag H V (a z.1) (b z.2) then p z else 0

variable {p q : X × Y → ℝ} {D : I → X × Y → ℝ} {A : ℝ}

theorem witnesses_cover (hp : Set.InjOn tag ↑P) (hq : Set.InjOn tag ↑Q)
    (hp' : G ⊆ P) (sub : H ⊆ P ∪ Q) (pos : ∀ z, 0 ≤ p z) (z : X × Y) :
    |if loose G H tag a b z then (0:ℝ) else p z| ≤
      ∑ V ∈ G.powerset, witnessMass tag G H a b p V z := by
  have nn (V : Finset I) (_ : V ∈ G.powerset) : 0 ≤ witnessMass tag G H a b p V z :=
    ite_nonneg (pos _) le_rfl
  split
  · rw [abs_zero]
    exact sum_nonneg nn
  next bad =>
    obtain ⟨V,hv,hit⟩ := not_loose hp hq hp' sub bad
    rw [abs_of_nonneg (pos z)]
    exact le_trans (ite_eq_left hit).symm.le (single_le_sum nn hv)

theorem witnesses_discount (ha : 1 ≤ A) (low : ∀ i z, (A⁻¹)^30 ≤ D i z)
    (hit : ∀ z, p z ≠ 0 → ∀ i j, i ≠ j → tag i = tag j →
      (a z.1 i).1 + (b z.2 i).1 = (a z.1 j).1 + (b z.2 j).1 → A⁻¹ ≤ D i z)
    (inj : Set.InjOn tag ↑G) (sub : G ⊆ H) (half : H.card ≤ 2*G.card)
    (V : Finset I) (z : X × Y) (hv : witnessMass tag G H a b p V z ≠ 0) :
    (A⁻¹)^(3*G.card) ≤ ∏ i ∈ H, D i z := by
  unfold witnessMass at hv
  split at hv
  · next h =>
      obtain ⟨hc,hm⟩ := h
      obtain ⟨hs,eq⟩ := double_witness (inj.mono (by exact hc.1)) (hc.1.trans sub) hc.2.2
      refine discount_mul ha (fun i => low i z) half hs ?_ ?_
      · rw [eq]
        have := hc.2.1
        omega
      intro i hi
      rcases mem_union.mp hi with hi | hi
      · obtain ⟨_,ne,he⟩ := hc.2.2 i hi
        exact hit z hv _ _ (Ne.symm ne) he.symm (hm i hi).symm
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      obtain ⟨_,ne,he⟩ := hc.2.2 j hj
      exact hit z hv _ _ ne he (hm j hj)
  exact False.elim (hv rfl)

end PolylogExtractors.Mosaic.Joint

end

/-! ## A common radix for the cell penalties -/

section

namespace PolylogExtractors.Mosaic.Joint

/-- Common base 2^⌊a/10⌋ for the decay factors in cell estimates. -/
@[expose] def radix (a : ℕ) := (2:ℝ)^(a/10)

variable {n a d e g u : ℕ} {μ : ℝ}

theorem radix_size (h : IndexRange n a) : (n:ℝ)^20 ≤ radix a := by
  have le : lostBits a ≤ a/10 := Nat.div_le_div_left (by unfold slackDen; decide) (by decide)
  unfold radix
  exact_mod_cast h.reserve.trans (Nat.pow_le_pow_right (by decide : 0 < 2) le)

theorem radix_large (h : IndexRange n a) : 2 ≤ radix a :=
  le_trans (by exact_mod_cast (show 2 ≤ n^20 by
    have := h.large
    exact (show 2 ≤ n by omega).trans (Nat.le_self_pow (by decide) _))) (radix_size h)

theorem radix_cost (h : IndexRange n a) (hd : d ≤ 3*a) :
    (radix a)⁻¹^50 * 2^d ≤ (radix a)⁻¹^16 := by
  have width := h.scale
  unfold slackDen at width
  have dif : 16*(a/10) + d ≤ 50*(a/10) := by omega
  rw [radix,inv_pow,inv_pow,← pow_mul,← pow_mul,inv_mul_le_iff₀ (by positivity),
    ← div_eq_mul_inv,le_div_iff₀ (by positivity),← pow_add]
  exact pow_le_pow_right₀ one_le_two (by omega)

theorem radix_rate (h : IndexRange n a) (hm : (2:ℝ)^a * μ ≤ a) :
    2 * μ + (radix a)⁻¹^16 ≤ (radix a)⁻¹^9 := by
  have hi := radix_large h
  have pos : 0 < radix a := lt_of_lt_of_le zero_lt_two hi
  have h₁ : 4 * (a:ℝ) ≤ radix a := by
    refine le_trans ?_ (radix_size h)
    have le : 4*a ≤ n^20 :=
      (Nat.mul_le_mul (by have := h.large; omega) h.small).trans
        ((sq n).ge.trans (Nat.pow_le_pow_right (by have := h.large; omega) (by decide)))
    exact_mod_cast le
  have h₂ : 4 * (radix a)^9 * μ ≤ 1 := by
    have eq : 4 * (radix a)^9 * μ ≤ (radix a)⁻¹ * (4 * (a:ℝ)) := by
      rw [le_inv_mul_iff₀ pos]
      have h₃ : radix a ^ 10 * μ ≤ a := by
        have pow : radix a ^ 10 ≤ (2:ℝ)^a := by
          rw [radix,← pow_mul]
          exact pow_le_pow_right₀ one_le_two (Nat.div_mul_le_self a 10)
        rcases le_total μ 0 with le|le
        · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) le).trans (Nat.cast_nonneg _)
        exact (mul_le_mul_of_nonneg_right pow le).trans hm
      linarith only [h₃]
    exact eq.trans ((inv_mul_le_iff₀ pos).mpr (by simpa only [mul_one] using h₁))
  have h₄ : 2*(radix a)⁻¹^16 ≤ (radix a)⁻¹^9 := by
    rw [inv_pow,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),
      le_inv_mul_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ radix a ^ 9)).trans
      (by rw [← pow_succ]; exact pow_le_pow_right₀ (by linarith) (by decide))
  have h₅ : 4 * μ ≤ (radix a)⁻¹^9 := by
    rw [inv_pow,← one_div,le_div_iff₀ (by positivity)]
    linarith only [h₂]
  linarith only [h₄,h₅]

theorem radix_tag (he : 318*(a:ℝ) ≤ tagSlack*e) (hu : u ≤ 2*g) :
    tagError g e ≤ (radix a)⁻¹^(790*u) := by
  rw [tagError,radix,inv_pow,← pow_mul,← Real.rpow_natCast,← Real.rpow_neg (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  have h₁ : a/10 * (790*u) ≤ 158*a*g := by
    calc
      _ = (a/10 * 10) * (79*u) := by ring
      _ ≤ a * (79*(2*g)) := Nat.mul_le_mul (Nat.div_mul_le_self _ _) (Nat.mul_le_mul_left _ hu)
      _ = _ := by ring
  have h₂ := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg g)
  have h₃ : (((a/10 * (790*u):ℕ)) : ℝ) ≤ (158:ℝ) * a * g := by exact_mod_cast h₁
  linarith only [h₂,h₃,mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (Nat.cast_nonneg g)]

end PolylogExtractors.Mosaic.Joint

end

/-! ## The two parity estimates for a fixed pair of passing paths -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {κ I X Y A : Type} [LinearOrder κ] [Fintype κ] [Fintype X] [Fintype Y]
  [LinearOrder I] [Fintype I] [Fintype A] [AddCommGroup A]
  {e f l d k : ℕ} {p : X → ℝ} {q : Y → ℝ} {P Q H G : Finset κ}
  {mul : Word f → Word f → Word f} {c : Word (e/2) → Word e → Word f}
  {π : Word f →ₗ[ZMod 2] Word d}
  {tag : κ → Word (e/2)} {a : X → κ → Site e f l} {b : Y → κ → Site e f l}
  {F : X → I → A} {L : Y → I → A}

/-- Product weight on distinct sums passing both paths on each side. -/
@[expose] def paired (p : X → ℝ) (q : Y → ℝ) (a : X → κ → Site e f l)
    (b : Y → κ → Site e f l) (F : X → I → A) (L : Y → I → A) (P Q : Finset κ) :=
  sectionWeight p q (crossing (cellChecks p a) P Q) (crossing (cellChecks q b) P Q) F L

theorem loose_parity (hc : MaskTagCorrelation l mul c) (onto : Function.Surjective π)
    (he : e ≤ 2*f*l) (room : Fintype.card κ + 1 ≤ 2^(e/2)) (wide : 318*(k:ℝ) ≤ tagSlack*e)
    (hp : Source p 0) (hq : Source q 0)
    (nonempty : H.Nonempty) (path : G ⊆ P ∨ G ⊆ Q)
    (sub : G ⊆ H) (half : G.card = (H.card+1)/2)
    (r : κ → Word d) (hr : ∀ i ∈ H, r i ≠ 0) :
    |∑ z, (if loose G H tag a b z then paired p q a b F L P Q z else 0) *
      ∏ i ∈ H, phase (r i) (read mul c π tag a b i z)| ≤
      Fintype.card (I → I) * ((radix k)⁻¹)^(790*H.card) := by
  have box := parity_box hc onto nonempty path half
    ((Nat.succ_le_succ (card_le_univ _)).trans room) sub he tag a b hp hq
    (loose G H tag a b) (single_same (tag := tag) (A := a) (B := b) sub)
    (fun _ _ h => h) r hr
  have h := probe (f := F) (g := L) box (fun _ => ()) (fun _ => ()) (loose G H tag a b)
    (fun z => ∏ i ∈ H, phase (r i) (read mul c π tag a b i z)) (fun _ _ => rfl)
  simp only [and_true] at h
  exact h.trans (mul_le_mul_of_nonneg_left (radix_tag wide (by omega)) (Nat.cast_nonneg _))

theorem witness_parity (hc : MaskTagCorrelation l mul c) (onto : Function.Surjective π)
    (he : e ≤ 2*f*l) (room : Fintype.card κ + 1 ≤ 2^(e/2)) (wide : 318*(k:ℝ) ≤ tagSlack*e)
    (hp : Source p 0) (hq : Source q 0) (path : G ⊆ P ∨ G ⊆ Q) (inj : Set.InjOn tag ↑G)
    (V U : Finset κ) (hu : U ⊆ G) (hn : U.Nonempty)
    (r : κ → Word d) (hr : ∀ i ∈ U, r i ≠ 0) :
    |∑ z, witnessMass tag G H a b (paired p q a b F L P Q) V z *
      ∏ i ∈ U, phase (r i) (read mul c π tag a b i z)| ≤
      Fintype.card (I → I) * ((radix k)⁻¹)^(790*U.card) := by
  obtain ⟨R,sub,eq⟩ := exists_subset_card_eq
    (show (U.card+1)/2 ≤ U.card by omega)
  have hs : R ⊆ P ∨ R ⊆ Q := path.imp (fun h => sub.trans (hu.trans h))
    (fun h => sub.trans (hu.trans h))
  have many (x : X) (y : Y) (_ : candidates tag G H V) :
      R.card ≤ 100 * (R.filter (singleAt tag U (a x) (b y))).card := by
    have all : R.filter (singleAt tag U (a x) (b y)) = R := filter_true_of_mem fun i hi k hk he _ =>
      inj (hu hk) (hu (sub hi)) he
    rw [all]
    omega
  have box := parity_box hc onto hn hs eq
    ((Nat.succ_le_succ (card_le_univ _)).trans room) sub he tag a b hp hq
    (fun _ => candidates tag G H V) (fun _ _ _ _ _ _ => Iff.rfl) many r hr
  have h := probe (f := F) (g := L) box (difLeft tag H V a) (difRight tag H V b)
    (fun _ => candidates tag G H V)
    (fun z => ∏ i ∈ U, phase (r i) (read mul c π tag a b i z)) (fun _ _ => rfl)
  simp only [meets_eq] at h
  exact h.trans (mul_le_mul_of_nonneg_left (radix_tag wide (by omega)) (Nat.cast_nonneg _))

end PolylogExtractors.Mosaic.Joint

end

/-! ## Interpolating parity estimates with the probability of a collision pattern -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Amplify

variable {X I : Type} [Fintype X] {d : ℕ} {p : X → ℝ} {C δ γ : ℝ}

/-- The existing parity comparison rescaled to an unnormalized signed measure. -/
theorem local_product (w : I → X → Word d) (S : Finset I)
    (f : I → Word d → ℝ) (hf : ∀ i, Weight (f i))
    (hc : 0 < C) (hd : 0 ≤ δ) (cost : δ * 2^d ≤ γ)
    (mass : |∑ x, p x| ≤ C)
    (bias : ∀ U ⊆ S, U.Nonempty → ∀ r : I → Word d, (∀ i ∈ U, r i ≠ 0) →
      |∑ x, p x * ∏ i ∈ U, phase (r i) (w i x)| ≤ C * δ ^ U.card) :
    |∑ x, p x * ∏ i ∈ S, f i (w i x)| ≤ C * (∏ i ∈ S, (|avg (f i)| + γ)) := by
  have total : |∑ x, p x / C| ≤ 1 := by
    rw [← sum_div,abs_div,abs_of_pos hc,div_le_one₀ hc]
    exact mass
  have other : ∀ U ⊆ S, U.Nonempty → ∀ r : I → Word d, (∀ i ∈ U, r i ≠ 0) →
      |∑ x, p x / C * ∏ i ∈ U, phase (r i) (w i x)| ≤ δ ^ U.card := by
    intro U hu hn r hr
    simp only [div_mul_eq_mul_div,← sum_div,abs_div,abs_of_pos hc,div_le_iff₀ hc]
    exact (bias U hu hn r hr).trans_eq (mul_comm ..)
  have h := parity_product_bound f hf hd cost total other
  simp only [div_mul_eq_mul_div,← sum_div,abs_div,abs_of_pos hc,div_le_iff₀ hc] at h
  exact h.trans_eq (mul_comm ..)

variable {g u : ℕ} {A P N t : ℝ}

/-- For an `a`-bit row alphabet the application takes `A = 2^⌊a/10⌋`.
For small supports only the event mass is used. -/
theorem interpolate (ha : 1 ≤ A) (hn : 0 ≤ N) (hp : 0 ≤ P)
    (h₁ : t ≤ P) (h₂ : t ≤ N * (A⁻¹)^(790*u)) :
    t ≤ (P*A^(5*g) + N*(A⁻¹)^(70*g)) * ((A⁻¹)^50)^u := by
  have pos := lt_of_lt_of_le zero_lt_one ha
  rw [← pow_mul,add_mul]
  by_cases h : 10*u ≤ g
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [mul_assoc,inv_pow,← div_eq_mul_inv]
    exact h₁.trans (le_mul_of_one_le_right hp ((one_le_div (by positivity)).mpr
      (pow_le_pow_right₀ ha (by omega))))
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [mul_assoc,← pow_add]
  exact h₂.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ ha) (by omega)) hn)

theorem absolute_center {μ : ℝ} {B : Finset (Word d)}
    (hμ : 0 < μ) (hm : μ ≤ 1/2) (hb : (B.card : ℝ) = μ * 2^d) :
    |avg (fun y => |markCenter μ B y|)| = 2 * μ := by
  have eq (y : Word d) : |markCenter μ B y| =
      markCenter μ B y + 2 * (if y ∈ B then 1 else 0) := by
    by_cases h : y ∈ B
    · rw [markCenter_hit (by linarith) h,ite_eq_left h]
      norm_num
    rw [markCenter_miss h,ite_eq_right h,mul_zero,add_zero]
    exact abs_of_nonneg (div_nonneg hμ.le (by linarith))
  have hit : avg (fun y => if y ∈ B then (1 : ℝ) else 0) = μ := by
    rw [avg, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
      mul_one, TV.card_real, hb, mul_div_cancel_right₀ _ (by positivity)]
  simp_rw [eq,Avg.add,Avg.cmul,markCenter_mean hb,zero_add,hit,abs_of_pos (by positivity : 0 < 2*μ)]

end PolylogExtractors.Mosaic.Joint

end

/-! ## Absolute values of cell factors on an exceptional pattern -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Amplify

variable {X I : Type} [Fintype X] {d : ℕ} {p : X → ℝ} {μ A N : ℝ}

theorem trivial_phase (hp : ∀ x, 0 ≤ p x) (w : I → X → Word d) (S : Finset I)
    (r : I → Word d) :
    |∑ x, p x * ∏ i ∈ S, phase (r i) (w i x)| ≤ ∑ x, p x := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  have eq : ∏ i ∈ S, |phase (r i) (w i x)| = 1 := by
    refine prod_eq_one fun i _ => ?_
    unfold phase sign
    split <;> simp
  rw [abs_mul,abs_prod,eq,mul_one,abs_of_nonneg (hp x)]

theorem absolute_bound (hp : ∀ x, 0 ≤ p x)
    (ha : 1 ≤ A) (hn : 0 < N) (hs : (A⁻¹)^50 * 2^d ≤ (A⁻¹)^16)
    (hμ : 0 < μ) (hm : μ ≤ 1/2) (rate : 2*μ + (A⁻¹)^16 ≤ (A⁻¹)^9)
    (w : I → X → Word d) (B : I → Finset (Word d))
    (hb : ∀ i, ((B i).card : ℝ) = μ * 2^d) (G : Finset I)
    (bias : ∀ U ⊆ G, U.Nonempty → ∀ r : I → Word d, (∀ i ∈ U, r i ≠ 0) →
      |∑ x, p x * ∏ i ∈ U, phase (r i) (w i x)| ≤ N * (A⁻¹)^(790*U.card)) :
    ∑ x, p x * ∏ i ∈ G, |markCenter μ (B i) (w i x)| ≤
      (∑ x, p x) * (A⁻¹)^(4*G.card) + N * (A⁻¹)^(79*G.card) := by
  have pos := lt_of_lt_of_le zero_lt_one ha
  let P := ∑ x, p x
  have hz : 0 ≤ P := sum_nonneg fun x _ => hp x
  let C := P * A^(5*G.card) + N * (A⁻¹)^(70*G.card)
  have hc : 0 < C := by unfold C; positivity
  have hP : |P| ≤ C := by
    rw [abs_of_nonneg hz]
    exact le_add_of_le_of_nonneg
      (le_mul_of_one_le_right hz (one_le_pow₀ ha)) (by positivity)
  let f (i : I) (y : Word d) := |markCenter μ (B i) y|
  have hf : ∀ i, Weight (f i) := fun i y => by
    rw [show f i y = |markCenter μ (B i) y| from rfl,abs_abs]
    exact markCenter_weight hμ hm _ _
  have hl := local_product w G f hf hc (by positivity) hs hP
    (fun U hu he r hr => interpolate ha hn.le hz (trivial_phase hp w U r) (bias U hu he r hr))
  have prod : (∏ i ∈ G, (|avg (f i)| + (A⁻¹)^16)) ≤ ((A⁻¹)^9)^G.card := by
    rw [← prod_const]
    refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
    unfold f
    rw [absolute_center hμ hm (hb i)]
    exact rate
  refine le_trans (le_abs_self _) (hl.trans ((mul_le_mul_of_nonneg_left prod hc.le).trans_eq ?_))
  unfold C
  rw [← pow_mul,add_mul,mul_assoc,mul_assoc N,← pow_add,
    show 9*G.card = 5*G.card + 4*G.card by omega,pow_add _ (5*G.card),inv_pow _ (5*G.card),
    ← mul_assoc (A^_),mul_inv_cancel₀ (by positivity),one_mul]
  rw [show 70*G.card + (5*G.card + 4*G.card) = 79*G.card by omega]

end PolylogExtractors.Mosaic.Joint

end
