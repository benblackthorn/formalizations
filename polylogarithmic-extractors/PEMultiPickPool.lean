module

public import PEBriefSlope
public import PEResolution
public import WGLevels

public section
noncomputable section

/-! # The indicator of a failed row of transcript tests -/

section

open Classical
open WalshRank.Gates
open WalshRank.Gates renaming phase → gatePhase

namespace PolylogExtractors.Mosaic

variable {X Y : Type} {L T n : ℕ} {P : X → Y → Prop}

-- The two inactive labels differ, so only an active rectangle gives equality.
private theorem hit_leaf (h : Brief.Hit T P) (a : Word n → X) (b : Word n → Y) :
    Leaf (2^T) (fun x y => gatePhase (P (a x) (b y))) := by
  obtain ⟨I, inst, size, A, B, cover, unique⟩ := h
  let e := (Fintype.equivFin I).symm
  let u (i : I) (x : Word n) : ℕ := if A i (a x) then 0 else 1
  let v (i : I) (y : Word n) : ℕ := if B i (b y) then 0 else 2
  refine ⟨?_, _, size, fun j => u (e j), fun j => v (e j), ?_⟩
  · intro x y
    by_cases hp : P (a x) (b y) <;> simp [gatePhase, hp]
  intro x y
  rw [Equiv.sum_comp e (fun i => if u i x = v i y then (1 : ℝ) else 0)]
  have test (i : I) : u i x = v i y ↔ A i (a x) ∧ B i (b y) := by
    by_cases ha : A i (a x) <;> by_cases hb : B i (b y) <;> simp [u, v, ha, hb]
  by_cases hp : P (a x) (b y)
  · obtain ⟨i, hi⟩ := (cover _ _).mp hp
    rw [Fintype.sum_eq_single i]
    · norm_num [gatePhase, hp, (test i).mpr hi]
    intro j hj
    exact ite_eq_right fun eq => hj (unique _ _ j i ((test j).mp eq) hi)
  · have miss (i : I) : u i x ≠ v i y :=
      fun eq => hp ((cover _ _).mpr ⟨i, (test i).mp eq⟩)
    simp [gatePhase, hp, miss]

private theorem row_phase (h : Brief.Row L T P) (a : Word n → X) (b : Word n → Y) :
    Computes (2^L) (2^T) 1 (fun x y => gatePhase (P (a x) (b y))) := by
  obtain ⟨I, inst, size, F, literals, row⟩ := h
  have child (i : I) :
      Computes (2^L) (2^T) 0 (fun x y => gatePhase (F i (a x) (b y))) := by
    rcases literals i with pos | neg
    · exact .input (hit_leaf pos a b)
    have flip : (fun x y => gatePhase (F i (a x) (b y))) =
        -(fun x y => gatePhase (¬ F i (a x) (b y))) := by
      funext x y
      by_cases hp : F i (a x) (b y) <;> simp [gatePhase, hp]
    rw [flip]
    exact .neg (.input (hit_leaf neg a b))
  let e := (Fintype.equivFin I).symm
  have truth (p : Prop) : gatePhase p = -1 ↔ p := by
    by_cases hp : p <;> norm_num [gatePhase, hp]
  have reindex (x y) : (∃ i, F i x y) ↔ ∃ j, F (e j) x y := e.surjective.exists
  have g := Computes.join (fun j x y => gatePhase (F (e j) (a x) (b y))) size
    (fun j => child (e j))
  unfold gate at g
  simpa only [truth, ← reindex, ← row] using g

variable [Fintype X] [Fintype Y]

-- Restrict a predictor on words to the two embedded domains.
private theorem low_of_words {f : X → Y → ℝ} {v : ℕ}
    (h : ∀ (n : ℕ) (a : Word n → X) (b : Word n → Y), Low (fun x y => f (a x) (b y)) v) :
    Low f v := by
  by_cases hp : Nonempty (X × Y)
  · let : Nonempty X := hp.map Prod.fst
    let : Nonempty Y := hp.map Prod.snd
    let n := max (Fintype.card X) (Fintype.card Y)
    have size : n ≤ Fintype.card (Word n) := by
      rw [show Fintype.card (Word n) = 2^n by simp [Word, ZMod.card]]
      exact Nat.lt_two_pow_self.le
    obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le ((le_max_left _ _).trans size)
    obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le ((le_max_right _ _).trans size)
    simpa only [Function.leftInverse_invFun a.injective _,
      Function.leftInverse_invFun b.injective _] using
      (h n (Function.invFun a) (Function.invFun b)).pre a b
  · have eq : f = fun _ _ => 1 := funext fun x => funext fun y => (hp ⟨(x, y)⟩).elim
    rw [eq]
    exact (Low.constant 0 v 1).pre (fun _ => 0) (fun _ => 0)

-- The affine change preserves the set of errors and adds at most one to the rank.
private theorem failed_indicator {H R : ℕ}
    (h : Lift.Fits (fun x y => gatePhase (P x y)) H R) :
    Lift.Fits (fun x y => Compression.ind (¬ P x y)) H (R+1) := by
  intro μ ν hμ hν
  obtain ⟨A, ha, he⟩ := h μ ν hμ hν
  let J : Matrix X Y ℂ := Matrix.vecMulVec (fun _ => 1) (fun _ => 1)
  refine ⟨(2 : ℂ)⁻¹ • (A + J), ?_, ?_⟩
  · have add : (A + J).rank ≤ A.rank + J.rank := by
      rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin,
        ← Matrix.finrank_range_mulVecLin, Matrix.mulVecLin_add]
      exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
        (Submodule.finrank_add_le_finrank_add_finrank _ _)
    have hj : J.rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero
      (by norm_num : (2 : ℂ)⁻¹ ≠ 0)), pow_succ, mul_two]
    exact add.trans (Nat.add_le_add ha (hj.trans (Nat.one_le_pow _ _ (by decide))))
  have entry (p : Prop) (z : ℂ) :
      (2 : ℂ)⁻¹ * (z + 1) = (Compression.ind (¬ p) : ℂ) ↔ z = (gatePhase p : ℂ) := by
    rw [inv_mul_eq_iff_eq_mul₀ (by norm_num : (2 : ℂ) ≠ 0), ← eq_sub_iff_add_eq]
    by_cases hp : p <;> norm_num [Compression.ind, gatePhase, hp]
  simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, J, Matrix.vecMulVec_apply,
    one_mul, entry] using he

/-- The log rank cost of a disjunction at precision `H` is `O(H L (L+T))`. -/
theorem single_or :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ {X Y : Type} [Fintype X] [Fintype Y] {L T H : ℕ} {P : X → Y → Prop},
      1 ≤ L → 1 ≤ H → Brief.Row L T P →
        Lift.Fits (fun x y => Compression.ind (¬ P x y)) H (K * H * L * (L + T)) := by
  obtain ⟨C, _, rank⟩ := formula_rank 1 le_rfl
  refine ⟨1024 * (C+1) + 1, Nat.succ_pos _, ?_⟩
  intro X Y _ _ L T H P hL hH h
  have ht : Test (fun x y => gatePhase (P x y)) (C * L * (L + T)) := by
    refine ⟨fun x y => by by_cases hp : P x y <;> simp [gatePhase, hp], low_of_words ?_⟩
    intro n a b
    have hr := (rank n _ _ L T _ hL le_rfl le_rfl (row_phase h a b)).2
    rw [show 2 * 1 - 1 = (1 : ℕ) by decide, pow_one] at hr
    exact hr
  refine (failed_indicator ((Lift.low hH ht).2 H le_rfl)).mono le_rfl ?_
  let s := L * (L + T)
  have hs : 1 ≤ s := Nat.mul_pos hL (hL.trans (Nat.le_add_right _ _))
  have hv : C * L * (L + T) + 1 ≤ (C+1) * s := by
    rw [mul_assoc, add_mul, one_mul]
    exact Nat.add_le_add_left hs _
  calc
    _ ≤ 1024 * ((C+1) * s) * H + s * H :=
      Nat.add_le_add (Nat.mul_le_mul_right H (Nat.mul_le_mul_left 1024 hv)) (Nat.mul_pos hs hH)
    _ = (1024 * (C+1) + 1) * H * L * (L + T) := by unfold s; ring

end PolylogExtractors.Mosaic

end

/-! ## Low-rank approximation after two labels -/

section

open Classical

namespace PolylogExtractors.Mosaic

open Finset Boxes

variable {X Y I J : Type}

private def miss (P : X → Y → ℝ) (M : Matrix X Y ℂ) (x : X) (y : Y) : ℝ :=
  if M x y = (P x y : ℂ) then 0 else 1

variable [Fintype X] [Fintype Y]

-- A null rectangle needs no conditional law and can use the zero matrix.
private theorem fit_box {μ : X → ℝ} {ν : Y → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    (s : Finset X) (t : Finset Y) {Q : X → Y → ℝ} {H L : ℕ} (h : Lift.Fits Q H L) :
    ∃ M : Matrix X Y ℂ, M.rank ≤ 2^L ∧
      onBox μ ν (s,t) (miss Q M) ≤ 1/(2:ℝ)^H * boxMass μ ν (s,t) := by
  rcases (mul_nonneg (nn hμ s) (nn hν t)).eq_or_lt with zero | pos
  · refine ⟨0, by simp, le_trans (b := boxMass μ ν (s,t)) ?_ ?_⟩
    · unfold boxMass onBox
      refine sum_le_sum fun x _ => sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hμ x) (hν y))
      unfold miss
      split <;> simp
    rw [side_product, ← zero, mul_zero]
  have hs := is_source hμ (pos_of_mul_pos_left pos (nn hν t))
  have ht := is_source hν (pos_of_mul_pos_right pos (nn hμ s))
  obtain ⟨M, hr, he⟩ := h _ _ hs ht
  refine ⟨M, hr, ?_⟩
  rw [side_product, ← div_le_iff₀ pos, ← restrict_box]
  simpa only [miss, mul_sum, mul_assoc] using he

variable [Fintype I] [Fintype J]

-- Left and right diagonal masks keep just the entries with the indicated labels.
private theorem rank_paste {L : ℕ} (a : X → I) (b : Y → J) (M : I → J → Matrix X Y ℂ)
    (hr : ∀ i j, (M i j).rank ≤ 2^L) :
    (Matrix.of fun x y => M (a x) (b y) x y).rank ≤ Fintype.card I * Fintype.card J * 2^L := by
  let D (i : I) := Matrix.diagonal fun x => if a x = i then (1 : ℂ) else 0
  let E (j : J) := Matrix.diagonal fun y => if b y = j then (1 : ℂ) else 0
  let N (z : I × J) := D z.1 * M z.1 z.2 * E z.2
  have eq : (Matrix.of fun x y => M (a x) (b y) x y) = ∑ z, N z := by
    ext x y
    rw [Matrix.sum_apply, Fintype.sum_prod_type]
    simp only [N, D, E, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_ite, mul_one, mul_zero]
    simp [ite_mul]
  have each (z : I × J) : (N z).rank ≤ 2^L :=
    (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_mul_le_right (D z.1) (M z.1 z.2)).trans (hr z.1 z.2))
  rw [eq]
  apply (Lift.Truncate.sum_rank univ N).trans
  simpa using sum_le_sum (s := univ) fun z _ => each z

/-- Disclosing two labels adds their lengths to the log rank and preserves precision. -/
theorem by_labels {H A B L : ℕ} (a : X → I) (b : Y → J) (P : X → Y → ℝ)
    (ha : Fintype.card I ≤ 2^A) (hb : Fintype.card J ≤ 2^B)
    (h : ∀ i j, ∃ Q : X → Y → ℝ, (∀ x y, a x = i → b y = j → P x y = Q x y) ∧
      Lift.Fits Q H L) : Lift.Fits P H (A + B + L) := by
  intro μ ν hμ hν
  let S (i : I) := univ.filter fun x => a x = i
  let T (j : J) := univ.filter fun y => b y = j
  choose Q agree fit using h
  choose M hr he using fun i j => fit_box hμ.1 hν.1 (S i) (T j) (fit i j)
  let R : Matrix X Y ℂ := Matrix.of fun x y => M (a x) (b y) x y
  refine ⟨R, (rank_paste a b M hr).trans ?_, ?_⟩
  · rw [pow_add, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul ha hb)
  have cell (i : I) (j : J) :
      onBox μ ν (S i,T j) (miss P R) ≤ 1/(2:ℝ)^H * boxMass μ ν (S i,T j) := by
    refine le_trans (le_of_eq ?_) (he i j)
    unfold onBox
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    have hi : a x = i := (mem_filter.mp hx).2
    have hj : b y = j := (mem_filter.mp hy).2
    simp only [miss, R, Matrix.of_apply, hi, hj, agree i j x y hi hj]
  have total (G : X → Y → ℝ) :
      (∑ i, ∑ j, onBox μ ν (S i,T j) G) = onBox μ ν (univ,univ) G := by
    unfold onBox
    rw [← sum_fiberwise univ a]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm (s := univ)]
    exact sum_congr rfl fun x _ => sum_fiberwise univ b _
  have bound := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => cell i j
  simp only [boxMass, ← mul_sum, total] at bound
  simpa only [onBox, miss, mul_assoc, ← mul_sum, mul_one, hμ.2.1, hν.2.1] using bound

/-- After the labels, one disjunction per rectangle suffices with a common constant. -/
theorem or_after_labels :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
      {H A B L T : ℕ}, 1 ≤ L → 1 ≤ H → ∀ (a : X → I) (b : Y → J) (P : X → Y → Prop),
      Fintype.card I ≤ 2^A → Fintype.card J ≤ 2^B →
      (∀ i j, ∃ Q : X → Y → Prop, (∀ x y, a x = i → b y = j → (P x y ↔ Q x y)) ∧
        Brief.Row L T Q) →
      Lift.Fits (fun x y => Compression.ind (¬ P x y)) H (A + B + K * H * L * (L + T)) := by
  obtain ⟨K, hK, row⟩ := single_or
  refine ⟨K, hK, ?_⟩
  intro X Y I J _ _ _ _ H A B L T hL hH a b P ha hb h
  refine by_labels a b _ ha hb ?_
  intro i j
  obtain ⟨Q, agree, hQ⟩ := h i j
  refine ⟨fun x y => Compression.ind (¬ Q x y), ?_, row hL hH hQ⟩
  intro x y hx hy
  rw [agree x y hx hy]

end PolylogExtractors.Mosaic

end

/-! ## Testing that a small collection of rows is entirely empty -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic

variable {I J X Y A D : Type} {b : ℕ}

private theorem single_message [Fintype D] (msg : X → D) (P : D → Y → Prop)
    (hd : Fintype.card D ≤ 2^b) : Brief.Hit b (fun x y => P (msg x) y) := by
  refine ⟨D,inferInstance,hd,fun i x => msg x = i,P,?_,?_⟩
  · intro x y
    exact ⟨fun h => ⟨_,rfl,h⟩,fun ⟨_,rfl,h⟩ => h⟩
  exact fun _ _ _ _ h g => h.1.symm.trans g.1

variable [Fintype J] [Fintype I]

private theorem Readout.miss (V : Readout I J X Y A D) (S : Finset I) (x : X) (y : Y) :
    (¬ ∃ k : S × J, V.hit k.1.val k.2 x y) ↔ S ⊆ empties (V.count x y) := by
  constructor
  · intro h i hi
    refine mem_filter.mpr ⟨mem_univ _,card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)⟩
    exact fun j hj => h ⟨(⟨i,hi⟩,j),(mem_filter.mp hj).2⟩
  rintro sub ⟨k,hk⟩
  have hi := (mem_filter.mp (sub k.1.property)).2
  exact (card_pos.mpr (show (univ.filter fun j => V.hit k.1.val j x y).Nonempty from
    ⟨k.2,mem_filter.mpr ⟨mem_univ _,hk⟩⟩)).ne' hi

/-- Exchange the bundle labels once, then use a disjunction of the hits.
The number of literals is at most the number of cells in the whole grid. -/
theorem fit_empty_groups :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {I J X Y A D : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [Fintype X] [Fintype Y] [Fintype A] [Fintype D] {r b a H t : ℕ},
    ∀ V : Readout I J X Y A D, 1 ≤ a → 1 ≤ H → Fintype.card I * Fintype.card J ≤ 2^a →
      Fintype.card A ≤ 2^r → Fintype.card D ≤ 2^b → ∀ S : Finset I, S.card ≤ t →
      Lift.Fits (fun x y => if S ⊆ empties (V.count x y) then 1 else 0) H
        (r*t + r*t + C*H*a*(a+b)) := by
  obtain ⟨C,hC,apply_or⟩ := or_after_labels
  refine ⟨C,hC,?_⟩
  intro I J X Y A D _ _ _ _ _ _ _ r b a H t V ha hH grid ha' hd S hs
  let l (x : X) (i : S) := V.left i.val x
  let k (y : Y) (i : S) := V.right i.val y
  let P (x : X) (y : Y) := ∃ z : S × J, V.hit z.1.val z.2 x y
  have size : Fintype.card (S → A) ≤ 2^(r*t) := by
    rw [Fintype.card_fun,Fintype.card_coe,pow_mul]
    exact (Nat.pow_le_pow_left ha' _).trans (Nat.pow_le_pow_right (by positivity) hs)
  have eq : (fun x y => if S ⊆ empties (V.count x y) then (1:ℝ) else 0) =
      (fun x y => Compression.ind (¬ P x y)) := by
    funext x y
    simp only [Compression.ind, P, V.miss]
  rw [eq]
  refine apply_or ha hH l k P size size ?_
  intro u v
  let F (z : S × J) (x : X) (y : Y) :=
    V.test z.1.val z.2 (u z.1) (v z.1) (V.cell z.1.val z.2 x) (V.other z.1.val z.2 y)
  refine ⟨fun x y => ∃ z, F z x y, ?_, S × J, inferInstance, ?_, F, ?_, fun _ _ => Iff.rfl⟩
  · intro x y hx hy
    subst u v
    exact Iff.rfl
  · rw [Fintype.card_prod, Fintype.card_coe]
    exact (Nat.mul_le_mul_right _ (card_le_univ S)).trans grid
  exact fun z => Or.inl (single_message (V.cell z.1.val z.2)
    (fun d y => V.test z.1.val z.2 (u z.1) (v z.1) d (V.other z.1.val z.2 y)) hd)

end PolylogExtractors.Mosaic

end

/-! ## Pooling the cost of the remaining actual row factors -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

/-- Logarithmic rank allowance for both bundle disclosures and a joint test of `t` rows. -/
@[expose] def groupPrice (C r b a H t : ℕ) := r*t + r*t + C*(H+a*t)*a*(a+b)

/-- All products of up to `t` empty-row indicators meet `groupPrice` outside one event of mass at
most `2^(-H)`. -/
@[expose] def PoolCost (C : ℕ) : Prop :=
  ∀ {I J X Y A D : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [Fintype X] [Fintype Y] [Fintype A] [Fintype D] {r b a H t : ℕ},
    ∀ V : Readout I J X Y A D, 1 ≤ a → 1 ≤ H → Fintype.card I + 1 ≤ 2^a →
      Fintype.card I * Fintype.card J ≤ 2^a →
      Fintype.card A ≤ 2^r → Fintype.card D ≤ 2^b →
      ∀ {p : X → ℝ} {q : Y → ℝ}, Source p 0 → Source q 0 →
      ∃ E : X → Y → Prop, chance p q E ≤ 1/(2:ℝ)^H ∧
        ∀ valid : X → Y → Prop, (∀ x y, valid x y → ¬ E x y) →
        ∀ S : Finset I, S.card ≤ t →
        pricedOn valid (groupPrice C r b a H t)
          (fun x y => ∏ i ∈ S, if V.count x y i = 0 then 1 else 0)

theorem pool_cost : ∃ C : ℕ, 1 ≤ C ∧ PoolCost C := by
  obtain ⟨C,hC,fits⟩ := fit_empty_groups
  refine ⟨C,hC,?_⟩
  intro I J X Y A D _ _ _ _ _ _ _ r b a H t V ha hH names grid hr hd p q hp hq
  let m (S : Finset I) (x : X) (y : Y) : ℝ := if S ⊆ empties (V.count x y) then 1 else 0
  have fit := fits (t := t) V ha (show 1 ≤ H+a*t by omega) grid hr hd
  obtain ⟨B,cost,eq⟩ := pool names m fit hp hq
  let E (x : X) (y : Y) := ¬ ∀ S, S.card ≤ t → B S x y = (m S x y : ℂ)
  refine ⟨E,?_,?_⟩
  · unfold chance E
    refine le_trans (le_of_eq ?_) eq
    refine sum_congr rfl fun x _ => congrArg (p x * ·) (sum_congr rfl fun y _ => ?_)
    split_ifs <;> rfl
  intro valid ok S hs
  refine ⟨B S,cost S hs,?_⟩
  intro x y good
  rw [not_not.mp (ok x y good) S hs]
  simp only [m,prod_boole,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero]
  have sub : S ⊆ empties (V.count x y) ↔ ∀ i ∈ S, V.count x y i = 0 := by
    simp [subset_iff,empties]
  simp only [sub]
  split_ifs <;> rfl

end PolylogExtractors.Mosaic.Joint

end
