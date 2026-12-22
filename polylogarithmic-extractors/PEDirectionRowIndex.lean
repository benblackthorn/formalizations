module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import PEName

public section
noncomputable section

/-! # A block of the Fourier argument at fixed advice -/

section

open Classical
namespace PolylogExtractors.Thick
open Replace Compression Tower

/-- Projection onto a prefix of the distinguished word. -/
@[expose] def firstBits (r l p : ℕ) : Word (width r l) →ₗ[ZMod 2] Word p where
  toFun x := window p 0 (original r l x)
  map_add' x y := by rw [map_add, Window.add]
  map_smul' c x := by
    rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) c with rfl|rfl <;>
      simp
    funext i
    simp [window,digit]

/-- All prefixes and the label values at those prefixes. -/
@[expose] def labels {r n : ℕ} (j : ℕ) (x : Bundle r n) (t : Bundle r (deg j)) :=
  fun i => name j (x i) (t i)

/-- A collision of evaluations at the distinguished prefix. -/
@[expose] def collide {r n l : ℕ} (j : ℕ) (x : Bundle r n)
    (w : Word (width r l)) (i : Fin r) :=
  value j (x (some i)) (firstBits r l (deg j) w) = value j (x none) (firstBits r l (deg j) w)

end PolylogExtractors.Thick

end

/-! ## The two coordinate axes in a subspace of a product -/

section

open Module

namespace PolylogExtractors.Directions

variable {K X Y : Type} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y]

/-- The image on the first coordinate of the kernel of the second. -/
@[expose] def axis (F G : X →ₗ[K] Y) : Submodule K Y := (LinearMap.ker G).map F

theorem axis_le_range (F G : X →ₗ[K] Y) : axis F G ≤ LinearMap.range F :=
  fun _ ⟨x, _, hx⟩ => ⟨x, hx⟩

theorem axis_rank [Module.Finite K X] (F G : X →ₗ[K] Y)
    (h : ∀ x, F x = 0 → G x = 0 → x = 0) :
    finrank K (LinearMap.range G) + finrank K (axis F G) = finrank K X := by
  have hinj : Function.Injective (F.comp (LinearMap.ker G).subtype) := by
    apply (injective_iff_map_eq_zero _).2
    intro x hx
    exact Subtype.ext (h x.val hx x.property)
  have e := LinearMap.finrank_range_of_inj hinj
  rw [LinearMap.range_comp, Submodule.range_subtype] at e
  rw [axis, e, G.finrank_range_add_finrank_ker]

theorem axis_sup_le (F G : X →ₗ[K] Y) (T : Y →ₗ[K] Y) :
    axis F G ⊔ (axis G F).map T ≤ LinearMap.range (F + T.comp G) := by
  apply sup_le
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨u, by simp [LinearMap.mem_ker.mp hu]⟩
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨v, by simp [LinearMap.mem_ker.mp hv]⟩

/-- If each new space costs at most g dimensions over U, all d spaces
    together cost at most dg dimensions. -/
theorem join_cost [Module.Finite K Y] {d g : ℕ} (U : Submodule K Y)
    (V : Fin d → Submodule K Y)
    (h : ∀ i, finrank K (U ⊔ V i : Submodule K Y) ≤ finrank K U + g) :
    finrank K (⨆ i, V i : Submodule K Y) ≤ finrank K U + d * g := by
  suffices ∀ S : Finset (Fin d), finrank K (U ⊔ S.sup V : Submodule K Y) ≤
      finrank K U + S.card * g by
    have a := this Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at a
    refine (Submodule.finrank_mono ?_).trans a
    exact le_sup_of_le_right (iSup_le fun i => Finset.le_sup (f := V) (Finset.mem_univ i))
  intro S
  induction S using Finset.induction_on with
  | empty => rw [Finset.sup_empty, sup_bot_eq, Finset.card_empty, Nat.zero_mul, Nat.add_zero]
  | insert i S hi ih =>
    have c := Submodule.finrank_sup_add_finrank_inf_eq (U ⊔ V i) (U ⊔ S.sup V)
    have a := Submodule.finrank_mono
      (show U ≤ (U ⊔ V i) ⊓ (U ⊔ S.sup V) from le_inf le_sup_left le_sup_left)
    rw [Finset.sup_insert, Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul]
    rw [show (U ⊔ V i) ⊔ (U ⊔ S.sup V) = U ⊔ (V i ⊔ S.sup V) by
      rw [sup_sup_sup_comm, sup_idem]] at c
    have b := h i
    omega

end PolylogExtractors.Directions

end

/-! ## A quantitative gain for a single halving -/

section

open Module

namespace PolylogExtractors.Directions

/-- The reciprocal of the relative gain in rate. -/
@[expose] def batch (d : ℕ) := 5000000 * (d + 1)

theorem batch_pos (d : ℕ) : 0 < batch d := by
  unfold batch
  omega

/-- All dimensions are integers. The gap between twice the best image
    dimension and the original dimension limits the cost of each grid map. -/
private theorem gain_arithmetic {d r q w u v t : ℕ}
    (hu : u ≤ q) (hv : v ≤ q) (hru : r ≤ u + q) (hrv : r ≤ v + q)
    (cost : t ≤ u + d * (2 * q - r))
    (grow : min v (w - v) ≤ 100000 * (t - v)) :
    9 * w ≤ 10 * q ∨ (batch d + 1) * r ≤ 2 * batch d * q := by
  by_cases large : 9 * w ≤ 10 * q
  · exact Or.inl large
  right
  have hr : r ≤ 2 * q := by omega
  suffices h : r ≤ batch d * (2 * q - r) by
    rw [Nat.mul_sub, ← Nat.mul_assoc, Nat.mul_comm (batch d) 2] at h
    rw [Nat.add_mul, Nat.one_mul]
    have := Nat.mul_le_mul_left (batch d) hr
    rw [← Nat.mul_assoc, Nat.mul_comm (batch d) 2] at this
    omega
  by_contra! h
  have low := (Nat.mul_le_mul_right (2 * q - r)
    (show 2 ≤ batch d by unfold batch; omega)).trans_lt h
  rw [batch, Nat.mul_assoc, Nat.add_mul, Nat.one_mul] at h
  omega

variable {K X Y : Type} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] [Module.Finite K X] [Module.Finite K Y]
  {d w : ℕ}

/-- Dimension expansion at a single width. -/
@[expose] def Expands (T : Fin d → Y →ₗ[K] Y) (w : ℕ) : Prop :=
  ∀ V : Submodule K Y,
    min (finrank K V) (w - finrank K V) ≤
      100000 * (finrank K (⨆ i, V.map (T i) : Submodule K Y) - finrank K V)

theorem gain {q : ℕ} (T : Fin d → Y →ₗ[K] Y) (expand : Expands T w)
    (F G : X →ₗ[K] Y) (h : ∀ x, F x = 0 → G x = 0 → x = 0)
    (hf : finrank K (LinearMap.range F) ≤ q) (hg : finrank K (LinearMap.range G) ≤ q)
    (ht : ∀ i, finrank K (LinearMap.range (F + (T i).comp G)) ≤ q) :
    9 * w ≤ 10 * q ∨ (batch d + 1) * finrank K X ≤ 2 * batch d * q := by
  have hu := (Submodule.finrank_mono (axis_le_range F G)).trans hf
  have hv := (Submodule.finrank_mono (axis_le_range G F)).trans hg
  have hru := axis_rank F G h
  have hrv := axis_rank G F fun x g f => h x f g
  refine gain_arithmetic hu hv (by omega) (by omega) ?_ (expand (axis G F))
  refine join_cost (axis F G) (fun i => (axis G F).map (T i)) fun i => ?_
  exact (Submodule.finrank_mono (axis_sup_le F G (T i))).trans ((ht i).trans (by omega))

end PolylogExtractors.Directions

end

/-! ## Choosing one of two projections or a grid combination -/

section

open Module

namespace PolylogExtractors.Directions

variable {n d w : ℕ}

/-- Read a block, using zeros beyond the original word. -/
@[expose] def strip (n w b : ℕ) : Lin n w where
  toFun := window w b
  map_add' x y := Window.add x y w b
  map_smul' c x := by
    funext i
    simp only [window, digit, Pi.smul_apply, RingHom.id_apply]
    split <;> simp

theorem strip_injective (h : n ≤ w) : Function.Injective (strip n w 0) := by
  intro x y hxy
  funext i
  have e := congrFun hxy ⟨i.val, i.isLt.trans_le h⟩
  change digit x (0 + i.val) = digit y (0 + i.val) at e
  rwa [Nat.zero_add, Window.get, Window.get] at e

theorem strip_joint (h : n ≤ 2 * w) (x : Word n)
    (hx : strip n w 0 x = 0) (hy : strip n w w x = 0) : x = 0 := by
  funext i
  by_cases hi : i.val < w
  · have e := congrFun hx ⟨i.val, hi⟩
    change digit x (0 + i.val) = 0 at e
    rwa [Nat.zero_add, Window.get] at e
  have e := congrFun hy ⟨i.val - w, by omega⟩
  change digit x (w + (i.val - w)) = 0 at e
  rwa [Nat.add_sub_of_le (by omega : w ≤ i.val), Window.get] at e

variable [NeZero d]

/-- The grid index is always defined, even when a projection is selected. -/
@[expose] def slot (d : ℕ) [NeZero d] (b : ℕ) : Fin d :=
  ⟨(b - 2) % d, Nat.mod_lt _ (NeZero.pos d)⟩

/-- The first two choices retain individual blocks. Later choices add a
    grid transform of the second block to the first. -/
@[expose] def half (n : ℕ) (P : Fin d → Grid.Pattern w) (b : ℕ) : Lin n w :=
  if b = 0 then strip n w 0 else
  if b = 1 then strip n w w else
  strip n w 0 + (Grid.act (ZMod 2) (P (slot d b))).comp (strip n w w)

theorem half_grid (P : Fin d → Grid.Pattern w) (i : Fin d) :
    half n P (i.val + 2) = strip n w 0 + (Grid.act (ZMod 2) (P i)).comp (strip n w w) := by
  have hi : slot d (i.val + 2) = i := Fin.ext (by simp [slot, Nat.mod_eq_of_lt i.isLt])
  rw [half, ite_eq_right (by omega), ite_eq_right (by omega), hi]

/-- Choose the largest image at this step. -/
theorem good_half (P : Fin d → Grid.Pattern w)
    (hg : Expands (fun i => Grid.act (ZMod 2) (P i)) w)
    (h : n ≤ 2 * w) (U : Submodule (ZMod 2) (Word n)) :
    ∃ b : Fin (d+2),
      let q := finrank (ZMod 2) (U.map (half n P b.val))
      9 * w ≤ 10 * q ∨ (batch d + 1) * finrank (ZMod 2) U ≤ 2 * batch d * q := by
  let q := fun b : Fin (d+2) => finrank (ZMod 2) (U.map (half n P b.val))
  obtain ⟨b, _, hb⟩ := Finset.exists_max_image Finset.univ q Finset.univ_nonempty
  have bound (j : ℕ) (hj : j < d+2) :
      finrank (ZMod 2) (LinearMap.range ((half n P j).comp U.subtype)) ≤ q b := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
    exact hb ⟨j,hj⟩ (Finset.mem_univ _)
  refine ⟨b, gain _ hg ((strip n w 0).comp U.subtype) ((strip n w w).comp U.subtype)
    (fun x f g => Subtype.ext (strip_joint h x.val f g)) ?_ ?_ ?_⟩
  · exact bound 0 (by omega)
  · exact bound 1 (by omega)
  · intro i
    have hx := bound (i.val + 2) (by omega)
    rw [half_grid] at hx
    exact hx

end PolylogExtractors.Directions

end

/-! ## One index for the projections and their distinct-index pairwise sums -/

section

namespace PolylogExtractors.Directions

/-- Number of index pairs i ≤ j in a list of length r. -/
@[expose] def tri (r : ℕ) := r * (r+1) / 2

theorem tri_succ (r : ℕ) : tri (r+1) = tri r + (r+1) := by
  unfold tri
  rw [show (r+1) * (r+1+1) = r * (r+1) + 2 * (r+1) by ring]
  omega

theorem tri_mono : Monotone tri :=
  monotone_nat_of_le_succ fun r => by rw [tri_succ]; omega

theorem tri_bounds (r : ℕ) : r ≤ tri r ∧ tri r ≤ r*r := by
  induction r with
  | zero => simp [tri]
  | succ r ih =>
    rw [tri_succ, Nat.succ_mul, Nat.mul_succ]
    omega

variable {r n m : ℕ}

theorem locate {t : ℕ} (h : t < tri r) :
    ∃ j : Fin r, tri j.val ≤ t ∧ t < tri (j.val+1) := by
  induction r with
  | zero => simp [tri] at h
  | succ r ih =>
    by_cases e : t < tri r
    · obtain ⟨j, hj⟩ := ih e
      exact ⟨j.castSucc, hj⟩
    exact ⟨Fin.last r, le_of_not_gt e, h⟩

/-- Rows are in groups of sizes 1 through r, indexed by their larger endpoint. -/
@[expose] def rowRight (t : Fin (tri r)) : Fin r := (locate t.isLt).choose

theorem rowRight_spec (t : Fin (tri r)) :
    tri (rowRight t).val ≤ t.val ∧ t.val < tri ((rowRight t).val+1) :=
  (locate t.isLt).choose_spec

/-- Smaller endpoint of the indexed pair, given by its offset within the triangular row. -/
@[expose] def rowLeft (t : Fin (tri r)) : Fin r :=
  ⟨t.val - tri (rowRight t).val, by
    have h := (rowRight_spec t).2
    rw [tri_succ] at h
    have := (rowRight t).isLt
    omega⟩

theorem rowRight_test (t : Fin (tri r)) (j : ℕ) :
    tri (j+1) ≤ t.val ↔ j < (rowRight t).val := by
  obtain ⟨lo, hi⟩ := rowRight_spec t
  refine ⟨fun h => ?_, fun h => (tri_mono h).trans lo⟩
  by_contra! a
  exact hi.not_ge ((tri_mono (Nat.succ_le_succ a)).trans h)

theorem encode_pair (i j : Fin r) (h : i ≤ j) :
    ∃ t : Fin (tri r), rowLeft t = i ∧ rowRight t = j := by
  have hi : tri j.val + i.val < tri (j.val + 1) := by
    rw [tri_succ]
    exact Nat.add_lt_add_left (Nat.lt_succ_of_le h) _
  let t : Fin (tri r) := ⟨tri j.val + i.val, hi.trans_le (tri_mono j.isLt)⟩
  have hj : rowRight t = j := by
    apply Fin.ext
    apply Nat.le_antisymm
    · exact le_of_not_gt (fun a => hi.not_ge ((rowRight_test t j.val).2 a))
    · apply le_of_not_gt
      intro e
      have a := (rowRight_spec t).2
      exact a.not_ge ((tri_mono e).trans (Nat.le_add_right _ _))
  refine ⟨t, ?_, hj⟩
  apply Fin.ext
  simp only [rowLeft, hj]
  exact Nat.add_sub_cancel_left _ _

/-- The diagonal contains the original maps. Every strict pair is used once. -/
@[expose] def pairRows (P : Fin r → Lin n m) (t : Fin (tri r)) : Lin n m :=
  if rowLeft t = rowRight t then P (rowRight t) else P (rowLeft t) + P (rowRight t)

theorem pairRows_base (P : Fin r → Lin n m) (i : Fin r) :
    ∃ a, pairRows P a = P i := by
  obtain ⟨t, hl, hr⟩ := encode_pair i i le_rfl
  exact ⟨t, by rw [pairRows, hl, hr, ite_eq_left rfl]⟩

theorem pairRows_pairs (P : Fin r → Lin n m) (i j : Fin r) (h : i < j) :
    ∃ a, pairRows P a = P i + P j := by
  obtain ⟨t, hl, hr⟩ := encode_pair i j h.le
  exact ⟨t, by rw [pairRows, hl, hr, ite_eq_right h.ne]⟩

end PolylogExtractors.Directions

end

/-! ## Programs for triangular row numbers and pairwise sums -/

section

open Finset

namespace PolylogExtractors.Directions

variable {X : Type} {N n m r : X → ℕ} {v : X → ℕ → ℕ}

theorem tri_program (a : Program N v r) : Program N v (fun x => tri (r x)) :=
  (a.mul (a.add (.const 1))).div (.const 2)

theorem right_count {r : ℕ} (t : Fin (tri r)) :
    (∑ j ∈ range r, if tri (j+1) ≤ t.val then 1 else 0) = (rowRight t).val := by
  have e : (range r).filter (fun j => tri (j+1) ≤ t.val) = range (rowRight t).val := by
    ext j
    simp only [mem_filter, mem_range, rowRight_test]
    exact and_iff_right_of_imp (fun h => h.trans (rowRight t).isLt)
  rw [← sum_filter, e, sum_const, card_range, smul_eq_mul, mul_one]

theorem right_program (hr : Small N v r) {t : (x : X) → Fin (tri (r x))}
    (pt : Program N v (fun x => (t x).val)) :
    Program N v (fun x => (rowRight (t x)).val) := by
  let f := fun (x : X) (j : ℕ) => if tri (j+1) ≤ (t x).val then 1 else 0
  have step := (tri_program (hr.index.p.add (.const 1))).chooseLE
    (pt.ix r) (.const 1) (.const 0)
  exact (Program.rangeSum (q := f) hr step).agree fun x => right_count (t x)

theorem left_program (hr : Small N v r) {t : (x : X) → Fin (tri (r x))}
    (pt : Program N v (fun x => (t x).val)) :
    Program N v (fun x => (rowLeft (t x)).val) :=
  pt.sub (tri_program (right_program hr (t := t) pt))

theorem eval_pairRows (P : (x : X) → Fin (r x) → Lin (n x) (m x))
    (t : (x : X) → Fin (tri (r x))) (u : (x : X) → Word (n x))
    (hm : Small N v m) (hr : Small N v r)
    (pt : Program N v (fun x => (t x).val))
    (hp : ∀ j : (x : X) → Fin (r x), Program N v (fun x => (j x).val) →
      Program N v (fun x => number (P x (j x) (u x)))) :
    Program N v (fun x => number (pairRows (P x) (t x) (u x))) := by
  let a := fun x => P x (rowLeft (t x)) (u x)
  let b := fun x => P x (rowRight (t x)) (u x)
  have l := left_program hr (t := t) pt
  have r' := right_program hr (t := t) pt
  have pa : Program N v (fun x => number (a x)) := hp _ l
  have pb : Program N v (fun x => number (b x)) := hp _ r'
  have plus : Program N v (fun x => number (a x + b x)) := by
    apply Program.bits hm
    have left := (pa.ix m).bit (i := fun z => z.2) hm.index
    have right := (pb.ix m).bit (i := fun z => z.2) hm.index
    exact ((left.add right).mod (.const 2)).agree fun _ => (ZMod.val_add _ _).symm
  refine (l.chooseEQ r' pb plus).agree fun x => ?_
  by_cases e : rowLeft (t x) = rowRight (t x)
  · rw [pairRows, ite_eq_left (congrArg Fin.val e), ite_eq_left e]
  · rw [pairRows, ite_eq_right (mt Fin.ext e), ite_eq_right e]
    rfl

end PolylogExtractors.Directions

end
