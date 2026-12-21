module

public import PEChangeCurvePackedRank
import WProductLaw

public section
noncomputable section

/-! # Exchanging a label before making a pointwise prediction -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Predict

open WalshRank hiding Word
variable {n h k v d : ℕ} {P : Word n → Word n → Prop}

variable {I : Type} [Fintype I]

private theorem slice_rank (f : Word n → I)
    (M : I → CM n) (a : Fintype.card I ≤ 2^d) (b : ∀ i, (M i).rank ≤ 2^v) :
    (Matrix.of fun x y => M (f x) x y).rank ≤ 2^(d+v) := by
  let N (i : I) := Matrix.diagonal (fun x => if f x = i then (1:ℂ) else 0) * M i
  have e : Matrix.of (fun x y => M (f x) x y) = ∑ i, N i := by
    ext x y
    simp [N,Matrix.sum_apply,Matrix.diagonal_mul]
  rw [e,pow_add]
  refine (rank_sum_le univ N).trans ?_
  refine (sum_le_sum (s := univ) fun i _ =>
    (Matrix.rank_mul_le_right _ _).trans (b i)).trans ?_
  simpa using Nat.mul_le_mul_right (2^v) a

theorem exact_slice (f : Word n → I)
    (g : I → Word n → Word n → Prop) (a : Fintype.card I ≤ 2^d)
    (b : ∀ i, Exact (g i) v) : Exact (fun x y => g (f x) x y) (d+v) :=
  slice_rank f (fun i => liftTable (Test (g i))) a b

theorem exact_swap (e : Exact P v) : Exact (fun x y => P y x) v :=
  (Matrix.rank_transpose (liftTable (Test P))).le.trans e

theorem cheap_slice (f : Word n → I)
    (g : I → Word n → Word n → Prop) (a : Fintype.card I ≤ 2^d)
    (b : ∀ i, Cheap (g i) v) : Cheap (fun x y => g (f x) x y) (d+v) := by
  choose Ω inst p M hp hs hM he using b
  refine ⟨∀ i, Ω i,inferInstance,fun w => ∏ i, p i (w i),
    fun w => Matrix.of fun x y => M (f x) (w (f x)) x y,
    fun _ => prod_nonneg fun i _ => hp i _,?_,fun w =>
      slice_rank f (fun i => M i (w i)) a (fun i => hM i _),?_⟩
  · rw [← Fintype.prod_sum p]
    simp [hs]
  intro x y
  have t := product_rejection p hs (f x)
    (fun w => M (f x) w x y = (Test (g (f x)) x y : ℂ))
  exact t.le.trans (he _ _ _)

theorem cheap_swap (e : Cheap P v) : Cheap (fun x y => P y x) v := by
  obtain ⟨Ω,inst,p,M,hp,hs,hM,he⟩ := e
  exact ⟨Ω,inst,p,fun i => (M i).transpose,hp,hs,
    fun i => (Matrix.rank_transpose _).le.trans (hM i),fun x y => he y x⟩

end PolylogExtractors.ChangeCurve.Predict

end

/-! ## Freezing a row panel before testing the individual columns -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Predict

open WalshRank hiding Word
variable {n h k v d : ℕ} {P : Word n → Word n → Prop}

open Mosaic

variable {J I U : Type} [Fintype J] [Fintype I] [Fintype U] {a : ℕ}

@[expose] def rowCost (a d v : ℕ) := d + (d + 128*a*(a+v+1))

theorem row_gate (p : Word n → I)
    (f : J → Word n → U) (g : I → I → J → U → U → Prop)
    (hh : 1 ≤ a) (z : Fintype.card J ≤ 2^a)
    (e : Fintype.card I ≤ 2^d) (u : Fintype.card U ≤ 2^v) :
    Cheap (fun x y => ∀ i, g (p x) (p y) i (f i x) (f i y)) (rowCost a d v) := by
  apply cheap_slice p (fun b x y => ∀ i, g b (p y) i (f i x) (f i y)) e
  intro b
  apply cheap_swap
  apply cheap_slice p (fun c y x => ∀ i, g b c i (f i x) (f i y)) e
  intro c
  apply many (fun i y x => g b c i (f i x) (f i y)) hh z
  intro i
  exact exact_rank (exact_protocol (f i) (fun l x => g b c i (f i x) l) u) _

omit [Fintype I] in
theorem no_hit {K : Type} [Field K] [Algebra (ZMod 2) K] {B : Type}
    [Fintype B] [DecidableEq B] {e f l : ℕ} (M : Mixer I J B K e f l d)
    (r : I) (w : J → Word d → Prop) (s : Word n → Slot I J B → Site e f l)
    (hh : 1 ≤ a) (z : Fintype.card J ≤ 2^a) :
    Cheap (fun x y => rowCount w (M.eval (s x+s y) r) = 0)
      (rowCost a (Fintype.card B * siteBits e f l) (siteBits e f l)) := by
  let p (x : Word n) (b : B) := s x ⟨r,.inr b⟩
  let g (u v : B → Site e f l) (j : J) (x y : Site e f l) :=
    ¬ w j (M.enc (M.π (taggedProduct M.mul M.coeff (M.tag ⟨r,.inl j⟩) (x+y)) +
      ∑ b, M.A j b * M.π (taggedProduct M.mul M.coeff (M.tag ⟨r,.inr b⟩) (u b + v b))))
  have eq (x y : Word n) : rowCount w (M.eval (s x+s y) r) = 0 ↔
      ∀ j, ¬ w j (M.eval (s x+s y) r j) := by
    simp [rowCount,filter_eq_empty_iff]
  simp only [eq]
  exact row_gate p (fun j x => s x ⟨r,.inl j⟩) g hh z
    (panel_card e f l).le (site_card e f l).le

end PolylogExtractors.ChangeCurve.Predict

end

/-! ## Charging all row tests in the quartic logarithmic budget -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Predict

open WalshRank hiding Word
variable {n h k v d : ℕ} {P : Word n → Word n → Prop}

@[expose] def rowFactor (b : ℕ) := rowCost 1 (b^2) b
@[expose] def listFactor (b : ℕ) := listCost 1 (rowFactor b)

theorem row_price {a b : ℕ} (g : 1 ≤ a) (u : d ≤ b^2*a^2) (w : v ≤ b*a) :
    rowCost a d v ≤ rowFactor b * a^2 := by
  have e : a+v+1 ≤ (1+b+1)*a := by rw [add_mul,add_mul,one_mul]; omega
  refine (Nat.add_le_add u (Nat.add_le_add u (Nat.mul_le_mul_left _ e))).trans_eq ?_
  unfold rowFactor rowCost
  ring

theorem list_price {a b : ℕ} (g : 1 ≤ a) (u : d ≤ b^2*a^2) (w : v ≤ b*a) :
    listCost a (rowCost a d v) ≤ listFactor b * a^4 := by
  have e := row_price g u w
  have m := Nat.pow_pos g (n := 2)
  have f := Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) a
  have k : a+4 ≤ (1+4)*a := by omega
  have j : rowCost a d v+1 ≤ (rowFactor b+1)*a^2 := by rw [add_mul,one_mul]; omega
  have c : a + (rowCost a d v+1)*(32*(a+4)) + 1 ≤
      (1+(rowFactor b+1)*(32*(1+4))+1)*a^3 := by
    refine (Nat.add_le_add (Nat.add_le_add f (Nat.mul_le_mul j
      (Nat.mul_le_mul_left 32 k))) (Nat.pow_pos g (n := 3))).trans_eq ?_
    ring
  refine (Nat.mul_le_mul_left (128*a) c).trans_eq ?_
  unfold listFactor listCost
  ring

end PolylogExtractors.ChangeCurve.Predict

end

/-! ## Pointwise selector rank on a folded grid -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Predict

open WalshRank hiding Word
variable {n h k v d : ℕ} {P : Word n → Word n → Prop}

open Mosaic Tower

variable {K : Type} [Field K] [Algebra (ZMod 2) K]
    {j e f l s b c : ℕ} {Q : FoldLayout j e f l}

theorem predict_empty (M : GridMixer K (deg j) e f l)
    (u : 1 ≤ deg j) (i : Cuts.State (deg j)) (s : ℕ) :
    Cheap (fun x y : Word n => i ∈ emptySet Q M s (x+y))
      (rowCost (deg j) (panelBits (deg j) e f l) (siteBits e f l)) := by
  simp only [emptySet,empties,mem_filter,mem_univ,true_and,Q.labels_add]
  have a := no_hit M i (fineHit (deg j) s i) (Q.labels (n := n)) u
    (by simp [Cuts.State])
  rw [show Fintype.card (BundleIndex (deg j)) = bundleCount (deg j) by
    simp [BundleIndex]] at a
  exact a

theorem predict_grid {m : ℕ} (M : GridMixer K (deg j) e f l)
    (sh : GridShape Q b) (hb : 25800*3^36 ≤ b) (p : 1 ≤ deg j)
    (dim : deg j = selectorWidth c n)
    (len : m * deg j = s) (w : Word s) (hw : w ≠ 0) :
    Cheap (fun x y : Word n => Strip.relabel len
      (packRows m (emptySet Q M s (x+y))) = w)
      ((listFactor b * scalePrice c^4) * scale n^4) := by
  apply Low.mono (packed_rank len _ p w hw (fun i => predict_empty M p i s))
  apply le_trans (list_price p (panel_price hb p sh.bits) sh.bits)
  rw [mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (width_bounds dim).2 _)

end PolylogExtractors.ChangeCurve.Predict

end

/-! ## The log-rank coefficient is uniform over all selector lengths -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Predict

open WalshRank hiding Word
variable {n h k v d : ℕ} {P : Word n → Word n → Prop}

open Mosaic Tower

theorem selector_rank {C₀ e₀ : ℕ} (mul : Multiplication e₀) (c : Coefficient e₀)
    (h₀ : 80 ≤ C₀) (h₁ : e₀ ≤ C₀) (C l : ℕ) (hl : 1 ≤ l)
    (p : SelectorCases C₀) (w : Word p.val.s) (hw : w ≠ 0) :
    Cheap (fun x y => runSelector mul c h₀ h₁ C l p (x+y) = w)
      ((listFactor (shapePrice l)*scalePrice C₀^4) * scale p.val.n^4) := by
  by_cases b : p.val.n < C*p.val.s*scale p.val.n^2
  · simpa [runSelector,selectAt,b] using
      fixed_predicate (n := p.val.n) (0 = w)
        ((listFactor (shapePrice l)*scalePrice C₀^4) * scale p.val.n^4)
  let j := runLevel C₀ p.val.n
  let e := runSize j (run_large h₁ p.val.n)
  have a : 80 ≤ deg j := h₀.trans (runLevel_ge C₀ p.val.n)
  have h : GridShape (runLayout j l) (shapePrice l) := run_shape rfl rfl rfl hl
  have small : 25800*3^36 ≤ shapePrice l := Nat.le_add_right _ _
  simp only [runSelector,selectAt,ite_eq_right b]
  exact predict_grid (kernelMixer a (runWidth_ge _) l (tripleBits j) (mul e) (c e)) h small
    (by omega) (c := C₀) rfl (Nat.div_mul_cancel p.property.2.1) w hw

end PolylogExtractors.ChangeCurve.Predict

end

/-! ## A projection selector with both uniform and pointwise rank bounds -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Predict

open WalshRank hiding Word
variable {n h k v d : ℕ} {P : Word n → Word n → Prop}

open Vary Mosaic Tower Mosaic.Joint

structure StrongPicker extends Picker where
  coeff : ℕ
  low : ∀ (p : SelectorCases c) (w : Word p.val.s), w ≠ 0 →
    Cheap (fun x y => σ p (x+y) = w) (coeff*scale p.val.n^4)

theorem picker_available : Nonempty StrongPicker := by
  obtain ⟨_,C₀,C,l,mul,c,high,width,hl,hC,L,_,law,run⟩ :=
    joint_construction maskTaggedProducts
  exact ⟨⟨⟨C₀,C,hC,L,runSelector mul c high width C l,law,run⟩,
    listFactor (shapePrice l)*scalePrice C₀^4,selector_rank mul c high width C l hl⟩⟩

end PolylogExtractors.ChangeCurve.Predict

end

/-! ## Using the selector only at nonzero answers -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Predict

open WalshRank hiding Word
variable {n h k v d : ℕ} {P : Word n → Word n → Prop}

@[expose] def menuCost (s v d : ℕ) := s+((v+1)*(32*(s+2))+1+(d+1))

/-- Guess each nonzero selector value to the same precision.
The zero value is accounted for by a single exact term. -/
theorem menu_rank {s : ℕ} (σ : Word n → Word s) (f : Word s → Word n → Word n → Prop)
    (base : ∀ w, Exact (f w) d)
    (slots : ∀ w ≠ 0, Cheap (fun x y => σ (x+y) = w) v)
    {r : ℕ} (hr : 1 ≤ r) :
    PRank (Test (fun x y => f (σ (x+y)) x y))
      (2^(s+((v+1)*(32*r)+1+(d+1)))) (((2^s : ℕ) : ℝ) * ((2:ℝ)^r)⁻¹) := by
  let g (w : Word s) := if w = 0 then Test (f 0) else
    delta (f 0) (f w) (fun x y => σ (x+y) = w)
  let R := (v+1)*(32*r)+1+(d+1)
  have h (w : Word s) : PRank (g w) (2^R) ((2:ℝ)^r)⁻¹ := by
    by_cases e : w = 0
    · subst w
      have a : Exact (f 0) R :=
        (base 0).trans (Nat.pow_le_pow_right (by decide) (by unfold R; omega))
      simpa [g] using exact_rank a r
    rw [show g w = _ from ite_eq_right e]
    exact correct (base 0) (base w)
      (amplify_rank (slots w e) hr)
  have w := Path.lincomb (fun _ => 1) g h
  have a : Fintype.card (Word s) = 2^s := by simp [Word,ZMod.card]
  have z : (fun x y => ∑ i, 1 * g i x y) = Test (fun x y => f (σ (x+y)) x y) := by
    funext x y
    have b (i : Word s) : 1*g i x y = (if i = 0 then Test (f 0) x y else 0) +
        delta (f 0) (f i) (fun x y => σ (x+y) = i) x y := by
      by_cases hi : i = 0
      · subst i
        simp [g,delta]
      simp [g,hi]
    simp only [b,sum_add_distrib,delta]
    simp
    rw [Fintype.sum_eq_single (σ (x+y)),ite_eq_left rfl,add_sub_cancel]
    exact fun i hi => ite_eq_right (Ne.symm hi)
  rw [z,a,← pow_add] at w
  exact w

theorem menu {s : ℕ} (σ : Word n → Word s) (f : Word s → Word n → Word n → Prop)
    (base : ∀ w, Exact (f w) d)
    (slots : ∀ w ≠ 0, Cheap (fun x y => σ (x+y) = w) v) :
    Cheap (fun x y => f (σ (x+y)) x y) (menuCost s v d) := by
  have w := menu_rank σ f base slots (by omega : 1 ≤ s+2)
  obtain ⟨Ω,i,p,M,hp,hs,hM,he⟩ := w
  refine ⟨Ω,i,p,M,hp,hs,hM,fun x y => (he x y).trans ?_⟩
  push_cast
  rw [← div_eq_mul_inv,pow_add,div_le_iff₀ (by positivity)]
  linarith only [show 0 < (2:ℝ)^s by positivity]

end PolylogExtractors.ChangeCurve.Predict

end

/-! ## The fixed-index projection and checksum transcript -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Predict

open WalshRank hiding Word
variable {n h k v d : ℕ} {P : Word n → Word n → Prop}

open Compression Tower

theorem exact_exchange {I : Type} [Fintype I] (a : Word n → I) (b : Word n → I)
    (g : I → I → Word n → Word n → Prop) (s : Fintype.card I ≤ 2^d)
    (u : ∀ i j, Exact (g i j) k) :
    Exact (fun x y => g (a x) (b y) x y) (d+(d+k)) := by
  apply exact_slice a (fun i x y => g i (b y) x y) s
  intro i
  exact exact_swap (exact_slice b (fun j y x => g i j x y) s (fun j => exact_swap (u i j)))

theorem fixed_value {j l : ℕ} (C : Word l → Word (deg j+deg j) → Word d)
    (A : Word d → Prop) (w : Word l) :
    Exact (fun x y : Word n => A (reply j C (x+y) w)) (deg j) := by
  let t := PolylogExtractors.window (deg j) 0 w
  have e (x y : Word n) :
      reply j C (x+y) w = C w (Fin.append t (value j x t + value j y t)) := by
    rw [← Compression.split]; rfl
  simp only [e]
  exact exact_protocol (fun x => value j x t)
    (fun a y => A (C w (Fin.append t (a + value j y t)))) (by simp [Word,ZMod.card])

theorem fixed_output {i j l : ℕ}
    (E : Word n → Word (deg i+deg i))
    (h : ∀ x y, E (x+y) = E x + E y)
    (C : Word l → Word (deg j+deg j) → Word d)
    (A : Word d → Prop) :
    Exact (fun x y => A (reply j C (x+y) (compress i l (E (x+y)))))
      (deg i+deg i+(deg i+deg i+deg j)) := by
  simp only [h]
  exact exact_exchange E E
    (fun a b x y => A (reply j C (x+y) (compress i l (a+b))))
    (by simp [Word,ZMod.card]) (fun _ _ => fixed_value C A _)

theorem output_rank {i j l s : ℕ}
    (σ : Word n → Word s)
    (E : Word s → Word n → Word (deg i+deg i))
    (h : ∀ w x y, E w (x+y) = E w x + E w y)
    (C : Word l → Word (deg j+deg j) → Word d)
    (slots : ∀ w ≠ 0, Cheap (fun x y => σ (x+y) = w) v)
    (A : Word d → Prop) :
    Cheap (fun x y => A (output i j σ E C (x+y)))
      (menuCost s v (deg i+deg i+(deg i+deg i+deg j))) :=
  menu σ (fun w x y => A (reply j C (x+y) (compress i l (E w (x+y)))))
    (fun w => fixed_output _ (h w) C A) slots

end PolylogExtractors.ChangeCurve.Predict

end
