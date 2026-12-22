module

public import PECellBudgetRatio
public import PEFieldLoop

public section
noncomputable section

/-! # Binary input polynomials and their collision sets -/

section

open Classical

namespace PolylogExtractors

namespace Tower

open Finset Polynomial

variable {n j : ℕ}

/-- Evaluate a binary word as a polynomial with constant coefficient first. -/
@[expose] def point (x : Word n) (a : K j) := ∑ i, x i • a ^ i.val

theorem point_add (x y : Word n) (a : K j) :
    point (x+y) a = point x a + point y a := by
  simp only [point, Pi.add_apply, add_smul, sum_add_distrib]

theorem point_zero (n : ℕ) (a : K j) : point (0 : Word n) a = 0 := by
  simp [point]

/-- Coefficient polynomial over any binary extension in the sequence. -/
@[expose] def data (j : ℕ) (x : Word n) : (K j)[X] :=
  ∑ i, monomial i.val (algebraMap (ZMod 2) (K j) (x i))

theorem data_coeff (j : ℕ) (x : Word n) (i : Fin n) :
    (data j x).coeff i = algebraMap (ZMod 2) (K j) (x i) := by
  rw [data,finsetSum_coeff]
  simp only [coeff_monomial,Finsupp.single_apply,Fin.val_inj]
  simp

theorem data_inj (j n : ℕ) : Function.Injective (data (n := n) j) := by
  intro x y h
  funext i
  apply (algebraMap (ZMod 2) (K j)).injective
  rw [← data_coeff, ← data_coeff,h]

theorem data_small (j : ℕ) (x : Word n) : (data j x).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans i.isLt.le

theorem data_eval (x : Word n) (t : K j) : eval t (data j x) = point x t := by
  simp only [point,data,eval_finsetSum,eval_monomial,Algebra.smul_def]

theorem collisions {x y : Word n} (h : x ≠ y) (j : ℕ) :
    (univ.filter fun a : K j => point x a = point y a).card ≤ n := by
  have hn : data j x - data j y ≠ 0 := sub_ne_zero.mpr (fun e => h (data_inj j n e))
  refine le_trans (card_le_degree_of_subset_roots (p := data j x - data j y) ?_)
    ((natDegree_sub_le _ _).trans (max_le (data_small _ _) (data_small _ _)))
  intro a ha
  rw [mem_roots hn,IsRoot.def,eval_sub,data_eval,data_eval,sub_eq_zero]
  exact (mem_filter.mp ha).2

theorem roots {x : Word n} (h : x ≠ 0) (j : ℕ) :
    (univ.filter fun a : K j => point x a = 0).card ≤ n := by
  simpa only [point_zero] using collisions h j

end Tower

open Tower

variable {X : Type} {n j r : X → ℕ} {v : X → ℕ → ℕ}
  {a : (x : X) → K (j x)} {y : (x : X) → Word (r x)}

theorem Program.scaleK {c : X → ZMod 2} (p : Program n v (fun x => (c x).val))
    (b : Program n v (fun x => encoded (a x))) :
    Program n v (fun x => encoded (c x • a x)) := by
  refine (p.branch (.const 0) b).agree fun x => ?_
  have two : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases two (c x) with h|h
  · simp [h,encoded,number]
  · simp [h,ZMod.val_one]

theorem Program.pointK (s : Small n v (fun x => q (j x))) (u : Small n v r)
    (a₁ : Program n v (fun x => encoded (a x))) (y₁ : Program n v (fun x => number (y x))) :
    Program n v (fun x => encoded (point (y x) (a x))) := by
  unfold point
  apply sumK s.degree u
  exact scaleK ((y₁.ix r).bit (i := fun z => z.2) u.index)
    (powK (j := fun z : Steps r => j z.1) (s.ix r) (a₁.ix r) u.index)

end PolylogExtractors

end

/-! ## Translation-invariant pieces and the cost of affine equations -/

section

open Classical

namespace PolylogExtractors

namespace Shift

open Finset

variable {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  {W : AddSubgroup X} {f : X → Y} {g : X → Z} {A : Finset X} {m n k : ℕ}

/-- The increment of a map is independent of the point of evaluation. -/
@[expose] def Plain (f : X → Y) : Prop := ∀ x h, f (x+h) = f x + (f h - f 0)

/-- There is a common translation in W realizing each output shift. -/
@[expose] def Moves (W : AddSubgroup X) (f : X → Y) : Prop :=
  ∀ y, ∃ h ∈ W, ∀ x, f (x+h) = f x + y

/-- A piece need only be closed under its stated translations. -/
@[expose] def Stable (A : Finset X) (W : AddSubgroup X) : Prop :=
  ∀ ⦃x⦄, x ∈ A → ∀ ⦃h⦄, h ∈ W → x+h ∈ A

/-- Remaining directions after fixing a map. -/
@[expose] def cut (W : AddSubgroup X) (f : X → Y) : AddSubgroup X where
  carrier := {h | h ∈ W ∧ ∀ x, f (x+h) = f x}
  zero_mem' := ⟨W.zero_mem,by simp⟩
  add_mem' := by
    rintro a b ⟨ha,ea⟩ ⟨hb,eb⟩
    exact ⟨W.add_mem ha hb,fun x => by rw [← add_assoc, eb, ea]⟩
  neg_mem' := by
    rintro a ⟨ha,ea⟩
    exact ⟨W.neg_mem ha,fun x => by simpa using (ea (x + -a)).symm⟩

omit [AddCommGroup Y] in
theorem cut_le (W : AddSubgroup X) (f : X → Y) : cut W f ≤ W :=
  fun _ h => h.1

theorem Stable.down (a : Stable A W) {U : AddSubgroup X} (h : U ≤ W) : Stable A U :=
  fun _ hx _ hu => a hx (h hu)

theorem Plain.const (a : Y) : Plain (fun _ : X => a) := by simp [Plain]

theorem Plain.added (a : Plain f) {g : Y → Z} (h : ∀ x y, g (x+y) = g x + g y) :
    Plain (fun x => g (f x)) := by
  have hb : ∀ x y, g (x-y) = g x - g y := by
    intro x y
    exact eq_sub_iff_add_eq.mpr (by rw [← h,sub_add_cancel])
  intro x b
  dsimp only
  rw [a,h,hb]

theorem Plain.of_word {F : Word n → Word m} (h : AffineWord F) : Plain F := by
  obtain ⟨L,c,e⟩ := h
  intro x y
  simp [e,map_add,add_comm,add_left_comm]

theorem Plain.free (a : Plain f) (h : Function.Surjective f) : Moves ⊤ f := by
  intro y
  obtain ⟨z,hz⟩ := h (y + f 0)
  exact ⟨z,AddSubgroup.mem_top _,fun x => by rw [a,hz,add_sub_cancel_right]⟩

theorem Plain.difference (a : Plain f) {x y : X} (h : f x = f y) (v : X) :
    f (v+(x-y)) = f v := by
  have e := a y (x-y)
  rw [add_sub_cancel, h] at e
  have b : f (x-y) - f 0 = 0 := add_left_cancel (e.symm.trans (add_zero _).symm)
  rw [a,b,add_zero]

theorem Plain.in_cut (a : Plain f) {x y : W} (h : f x = f y) :
    (x.val-y.val) ∈ cut W f :=
  ⟨W.sub_mem x.property y.property, a.difference h⟩

omit [AddCommGroup Y] in
/-- Choose a representative with the same image, including for a zero-dimensional
    ambient space. -/
theorem reps (f : X → Y) (W : AddSubgroup X) :
    ∃ r : Y → W, ∀ h : W, f (r (f h)) = f h := by
  let g : W → Y := fun x => f x
  exact ⟨Function.invFun g, fun h => show g (Function.invFun g (g h)) = g h from
    Function.apply_invFun_apply⟩

end Shift
end PolylogExtractors

end

/-! ## How much freedom remains after additional disclosures -/

section

open Classical

namespace PolylogExtractors

namespace Shift

open Finset

variable {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  {W : AddSubgroup X} {f : X → Y} {g : X → Z} {A : Finset X} {m n k : ℕ}

/-- At most m bits of loss on every piece invariant under W. -/
@[expose] def Rich (W : AddSubgroup X) (f : X → Y) (m : ℕ) : Prop :=
  ∀ A, Stable A W → ∀ T : Finset Y,
    (A.filter fun x => f x ∈ T).card * Nat.card Y ≤ A.card * (2^m * T.card)

omit [AddCommGroup Y] in
theorem Rich.down (h : Rich W f m) {U : AddSubgroup X} (e : W ≤ U) :
    Rich U f m := fun A a T => h A (a.down e) T

theorem Moves.after [Finite Y] [Finite Z]
    (h : Moves W f) (a : Plain g) (r : Nat.card Z ≤ 2^m) :
    Rich (cut W g) f m := by
  intro A hA T
  choose t ht he using h
  obtain ⟨s,hs⟩ := reps g W
  let R (y : Y) := s (g (t y))
  let shift (y : Y) := t y - (R y).val
  have e (y : Y) : shift y ∈ cut W g :=
    a.in_cut (x := ⟨t y, ht y⟩) (y := R y) (hs ⟨t y, ht y⟩).symm
  let B := A.filter fun x => f x ∈ T
  let u : B × Y → A × Z × T := fun v =>
    (⟨v.1.val + shift v.2,hA (mem_filter.mp v.1.property).1 (e v.2)⟩,
      g (t v.2),⟨f v.1.val, (mem_filter.mp v.1.property).2⟩)
  have hu : Function.Injective u := by
    rintro ⟨x,b⟩ ⟨y,c⟩ hxy
    have e₁ : x.val + shift b = y.val + shift c :=
      congrArg (fun v : A × Z × T => v.1.val) hxy
    have e₂ : g (t b) = g (t c) := congrArg (fun v : A × Z × T => v.2.1) hxy
    have e₃ : f x.val = f y.val := congrArg (fun v : A × Z × T => v.2.2.val) hxy
    unfold shift R at e₁
    rw [e₂,← add_sub_assoc, ← add_sub_assoc] at e₁
    have w := sub_left_injective e₁
    have u := congrArg f w
    change f (x.val+t b) = f (y.val+t c) at u
    rw [he,he,e₃] at u
    obtain rfl := add_left_cancel u
    have : x = y := Subtype.ext (add_right_cancel w)
    rw [this]
  have hc := Nat.card_le_card_of_injective _ hu
  simp only [Nat.card_prod, Nat.card_eq_fintype_card (α := ↥B), Fintype.card_coe,
    Nat.card_eq_fintype_card (α := ↥A),Nat.card_eq_fintype_card (α := ↥T)] at hc
  exact hc.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ r))

theorem Moves.rich [Finite Y] (h : Moves W f) : Rich W f 0 := by
  let g := fun _ : X => (0 : Word 0)
  have e : Nat.card (Word 0) ≤ 2^0 := by rw [Nat.card_eq_fintype_card,TV.card]
  exact (h.after (Plain.const (0 : Word 0)) e).down (cut_le _ g)

end Shift
end PolylogExtractors

end

/-! ## Simultaneous prescription at distinct keys -/

section

open Classical

namespace PolylogExtractors

namespace Shift

open Finset

variable {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  {W : AddSubgroup X} {f : X → Y} {g : X → Z} {A : Finset X} {m n k : ℕ}

variable {D : Type} {F : D → X → Y}

/-- Any `m+1` distinct keys allow simultaneous prescription of their outputs. -/
@[expose] def Interpolates (m : ℕ) (F : D → X → Y) : Prop :=
  ∀ a : Fin (m+1) → D, Function.Injective a →
    Function.Surjective (fun x i => F (a i) x)

end Shift
end PolylogExtractors

end

/-! ## Prescribing several binary outputs by interpolation -/

section

open Classical

namespace PolylogExtractors

namespace Interp

open Finset Polynomial Tower

variable {j m L w n b : ℕ}

/-- Polynomial with the specified consecutive coefficients. -/
@[expose] def polyOf (a : Fin (m+1) → K j) : (K j)[X] := ∑ i, monomial i.val (a i)

theorem coeff (a : Fin (m+1) → K j) (i : Fin (m+1)) :
    (polyOf a).coeff i = a i := by
  simp [polyOf,coeff_monomial,Finsupp.single_apply,Fin.val_inj]

theorem low (a : Fin (m+1) → K j) : (polyOf a).natDegree ≤ m :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_monomial_le _).trans (Nat.le_of_lt_succ i.isLt)

theorem prescribe {u : Fin (m+1) → K j} (h : Function.Injective u)
    (y : Fin (m+1) → K j) :
    ∃ a : Fin (m+1) → K j, ∀ i, (∑ k, a k * u i ^ k.val) = y i := by
  have hi : Function.Injective (fun a : Fin (m+1) → K j => fun i => eval (u i) (polyOf a)) := by
    intro a b e
    have he : polyOf a - polyOf b = 0 := by
      by_contra hn
      have t : (univ.image u).card ≤ m := by
        refine le_trans (card_le_degree_of_subset_roots (p := polyOf a - polyOf b) ?_)
          ((natDegree_sub_le _ _).trans (max_le (low _) (low _)))
        intro z hz
        change z ∈ univ.image u at hz
        obtain ⟨i,_,rfl⟩ := mem_image.mp hz
        rw [mem_roots hn,IsRoot.def,eval_sub,sub_eq_zero]
        exact congrFun e i
      rw [card_image_of_injective _ h,card_univ,Fintype.card_fin] at t
      omega
    funext i
    rw [← coeff a, ← coeff b, sub_eq_zero.mp he]
  obtain ⟨a,ha⟩ := Finite.surjective_of_injective hi y
  exact ⟨a,fun i => by simpa only [polyOf,eval_finsetSum,eval_monomial] using congrFun ha i⟩

/-- A block starts at the same place in each layer of L bits. -/
@[expose] def cell (j L : ℕ) (x : Word n) (b i : ℕ) : K j :=
  (bits j).symm (window (deg j) (deg j*b+L*i) x)

/-- The b-th polynomial evaluated at a key. -/
@[expose] def run (m L : ℕ) (x : Word n) (b : ℕ) (z : K j) :=
  ∑ i : Fin (m+1), cell j L x b i * z^i.val

/-- Read consecutive blocks and truncate the last one. -/
@[expose] def family (j m L w : ℕ) (z : Word (deg j)) (x : Word n) : Word w :=
  fun i => bits j (run m L x (i.val / deg j) ((bits j).symm z))
    ⟨i.val % deg j,Nat.mod_lt _ (degree_pos _)⟩

theorem add (z : Word (deg j)) (x y : Word n) :
    family j m L w z (x+y) = family j m L w z x + family j m L w z y := by
  funext i
  simp only [family,run,cell,Window.add,map_add,add_mul,sum_add_distrib,Pi.add_apply]

/-- Arrange all the interpolation coefficients as one binary string. -/
@[expose] def store (n L : ℕ) (a : ℕ → Fin (m+1) → K j) : Word n :=
  fun i => if h : i.val / L < m+1 then
    bits j (a (i.val % L / deg j) ⟨_,h⟩) ⟨i.val % L % deg j,Nat.mod_lt _ (degree_pos _)⟩
    else 0

theorem retrieve (a : ℕ → Fin (m+1) → K j) (i : Fin (m+1))
    (h : L*(m+1) ≤ n) (hb : deg j * (b+1) ≤ L) :
    cell j L (store n L a) b i = a b i := by
  have hd := degree_pos j
  rw [Nat.mul_succ] at hb
  have hL : 0 < L := by omega
  rw [cell, LinearEquiv.symm_apply_eq]
  funext k
  have hk := k.isLt
  let u := k.val + deg j * b
  have hu : u < L := by unfold u; omega
  have hh : u + L*i.val < n := by
    have z := Nat.mul_le_mul_left L i.isLt
    rw [Nat.mul_succ] at z
    omega
  rw [window, show deg j*b+L*i.val+k.val = u + L*i.val by unfold u; ring,
    digit,dite_eq_left hh]
  have e : (u+L*i.val)/L = i.val := by
    rw [Nat.add_mul_div_left _ _ hL,Nat.div_eq_of_lt hu,zero_add]
  have e' : u / deg j = b := by
    rw [show u = k.val + deg j * b from rfl, Nat.add_mul_div_left _ _ hd,
      Nat.div_eq_of_lt hk,zero_add]
  have e'' : u % deg j = k.val := by
    rw [show u = k.val + deg j * b from rfl,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hk]
  simp only [store,e,dite_eq_left i.isLt,Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu,
    e',e'']

theorem complete (hd : deg j ∣ L) (hw : w ≤ L) (i : Fin w) :
    deg j * (i.val / deg j + 1) ≤ L := by
  obtain ⟨u,rfl⟩ := hd
  exact Nat.mul_le_mul_left _ (Nat.div_lt_of_lt_mul (i.isLt.trans_le hw))

/-- Simultaneous evaluation at any `m+1` distinct keys is onto. -/
theorem all (h : L*(m+1) ≤ n) (hd : deg j ∣ L) (hw : w ≤ L) :
    Shift.Interpolates m (family (n := n) j m L w) := by
  intro key hin y
  have hi : Function.Injective (fun i => (bits j).symm (key i)) :=
    (bits j).symm.injective.comp hin
  choose a ha using fun b => prescribe hi
    (fun i => (bits j).symm (window (deg j) (deg j*b) (y i)))
  refine ⟨store n L a,?_⟩
  funext i k
  let b := k.val / deg j
  have e : run m L (store n L a) b ((bits j).symm (key i)) =
      (bits j).symm (window (deg j) (deg j*b) (y i)) := by
    rw [run]
    have u : deg j * (b+1) ≤ L := complete hd hw k
    simp_rw [fun r : Fin (m+1) => retrieve a r h u]
    exact ha b i
  change bits j (run m L (store n L a) b ((bits j).symm (key i)))
    ⟨k.val % deg j, Nat.mod_lt _ (degree_pos _)⟩ = _
  rw [e, LinearEquiv.apply_symm_apply,window]
  change digit (y i) (deg j * b + k.val % deg j) = y i k
  rw [show deg j*b + k.val % deg j = k.val from Nat.div_add_mod _ _,Window.get]

end Interp
end PolylogExtractors

end
