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

/-- Log rank budget for fixing both row panels before testing all columns. -/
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

/-- Coefficient of the quadratic log rank bound for one row test. -/
@[expose] def rowFactor (b : ℕ) := rowCost 1 (b^2) b
/-- Coefficient of the quartic log rank bound for the packed row list. -/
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

/-- A selector with uniform probabilistic rank bounds for all nonzero output events. -/
structure StrongPicker extends Picker where
  /-- Coefficient of `scale n ^ 4` in the selector’s log rank bound. -/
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

/-- Log rank budget for selecting among exact tests with a default at zero. -/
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

/-! # Charging a fixed-index transcript and the selector to the seed entropy -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Predict

open WalshRank hiding Word
variable {n h k v d : ℕ} {P : Word n → Word n → Prop}

open Vary

/-- Log rank allowance per entropy bit for tests on the first seed. -/
@[expose] def budget (B C : ℕ) := 128*8*B + 96*(C+1)*8*B + 8*B + 4

theorem menu_price {B C s a m j : ℕ} (hs : 0 < s) (ha : 0 < a)
    (u : s*a ≤ 8*B*k) (v : m ≤ k) (w : j ≤ 128*s) :
    menuCost s (C*a) (m+(m+j)) ≤ budget B C * k := by
  have z : s ≤ 8*B*k := (Nat.le_mul_of_pos_right s ha).trans u
  have y : s+2 ≤ 3*s := by omega
  have c : C*a+1 ≤ (C+1)*a := by rw [add_mul,one_mul]; omega
  have r : (C*a+1)*(32*(s+2)) ≤ 96*(C+1)*8*B*k := by
    refine (Nat.mul_le_mul c (Nat.mul_le_mul_left 32 y)).trans ?_
    apply le_trans _ ((Nat.mul_le_mul_left (96*(C+1)) u).trans_eq (by ring))
    exact le_of_eq (by ring)
  have m : 1 ≤ k := by
    by_contra! h
    have : k = 0 := by omega
    rw [this,mul_zero] at z
    omega
  unfold menuCost budget
  simp only [add_mul, mul_assoc] at *
  omega

theorem budget_scale {u : Adviser} {v : Picker} (p : LogCase u v) :
    p.job.s * scale p.p.n ^ 4 ≤ 8*v.B*p.p.k := by
  have e : precision p.p * scale p.p.n^4 ≤ p.p.k := by
    refine le_trans ?_ p.entropy
    rw [show scale p.p.n^4 = (scale p.p.n^2)^2 by ring]
    have a : precision p.p ≤ p.p.price := by
      refine (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos p.p.R) (n := 4))).trans ?_
      exact Nat.le_mul_of_pos_right _ (log_pos (Nat.succ_pos p.p.R))
    exact Nat.mul_le_mul (a.trans (Nat.le_mul_of_pos_left _ (logFee_pos _ _)))
      (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)
  refine (Nat.mul_le_mul_right _ p.job.upper).trans ?_
  exact le_trans (le_of_eq (show 2^3*(v.B*precision p.p)*scale p.p.n^4 =
    8*v.B*(precision p.p*scale p.p.n^4) by ring)) (Nat.mul_le_mul_left _ e)

end PolylogExtractors.ChangeCurve.Predict

end

/-! ## Every first-seed level is a pointwise test with log rank linear in entropy -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Predict

open WalshRank hiding Word
variable {n h k v d : ℕ} {P : Word n → Word n → Prop}

open Vary

theorem log_rank (u : Adviser) (v : StrongPicker) (p : LogCase u v.toPicker)
    (A : Word p.p.d → Prop) :
    Cheap (fun x y => A (p.eval (x+y))) (budget v.B v.coeff * p.p.k) := by
  apply Low.mono (output_rank p.σ p.E p.additive (u.G p.job.request)
    (v.low (v.shape p.p p.input)) A)
  have z : 0 < scale p.p.n := by unfold scale; omega
  have h : p.job.m ≤ p.p.k := by
    have := p.range.2
    change Tower.deg p.i + Tower.deg p.i ≤ _
    omega
  exact menu_price (Tower.degree_pos _) (Nat.pow_pos z) (budget_scale p) h p.job.key_range.2

end PolylogExtractors.ChangeCurve.Predict

end

/-! ## A fine prediction at the precision of the selector field -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Predict

open WalshRank hiding Word
variable {n h k v d : ℕ} {P : Word n → Word n → Prop}

theorem precise_menu {s : ℕ} (σ : Word n → Word s) (f : Word s → Word n → Word n → Prop)
    (base : ∀ w, Exact (f w) d)
    (slots : ∀ w ≠ 0, Cheap (fun x y => σ (x+y) = w) v) :
    PRank (Test (fun x y => f (σ (x+y)) x y)) (2^(2*menuCost s v d)) ((2:ℝ)^s)⁻¹ := by
  let R := (v+1)*(32*(s+(s+2)))+1+(d+1)
  have w := menu_rank σ f base slots (by omega : 1 ≤ s+(s+2))
  obtain ⟨Ω,i,p,M,hp,hs,hM,he⟩ := w

  have cost : s+R ≤ 2*menuCost s v d := by
    unfold R menuCost
    ring_nf
    omega
  refine ⟨Ω,i,p,M,hp,hs,fun t => (hM t).trans (Nat.pow_le_pow_right (by decide) cost),
    fun x y => (he x y).trans ?_⟩
  push_cast
  rw [← div_eq_mul_inv,pow_add,← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [one_mul,← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end PolylogExtractors.ChangeCurve.Predict

end

/-! ## High-accuracy prediction of every first-stage event before the hash -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Predict

open WalshRank hiding Word
variable {n h k v d : ℕ} {P : Word n → Word n → Prop}

open Vary Tower Compression

theorem precise_log (u : Adviser) (v : StrongPicker) (p : LogCase u v.toPicker)
    (A : Word p.p.d → Prop) :
    PRank (Test (fun x y => A (p.eval (x+y))))
      (2^(2*budget v.B v.coeff * p.p.k)) ((2:ℝ)^(p.p.a+2))⁻¹ := by
  have z : 0 < scale p.p.n := by unfold scale; omega
  have h : p.job.m ≤ p.p.k := by
    have := p.range.2
    change Tower.deg p.i + Tower.deg p.i ≤ _
    omega
  have price := menu_price (C := v.coeff) (degree_pos _) (Nat.pow_pos z)
    (budget_scale p) h p.job.key_range.2
  obtain ⟨Ω,o,b,M,hb,hs,hM,he⟩ :=
    precise_menu p.σ (fun w x y =>
      A (reply p.job.j (u.G p.job.request) (x+y) (compress p.i p.job.l (p.E w (x+y)))))
      (fun w => fixed_output _ (p.additive w) _ A) (v.low (v.shape p.p p.input))
  have k : p.p.a+2 ≤ p.job.s := by
    have e : precision p.p ≤ p.job.s := p.job.key_lower.1
    unfold precision scale at e
    omega
  refine ⟨Ω,o,b,M,hb,hs,fun i => (hM i).trans (Nat.pow_le_pow_right (by decide) ?_),
    fun x y => (he x y).trans (inv_anti₀ (by positivity)
      (pow_le_pow_right₀ (by norm_num) k))⟩
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ price

end PolylogExtractors.ChangeCurve.Predict

end

/-! ## The same entropy budget at fine precision on every first-seed test -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve

/-- Extra accuracy is needed before combining a large family of address tests. -/
structure PreciseSeed extends RankSeed where
  fine : ∀ (i : SeedDomain C) (A : Word i.val.d → Prop),
    WalshRank.PRank (fun x y => sign (A (G i (x+y)))) (2^(C*i.val.k))
      ((2:ℝ)^(i.val.a+2))⁻¹

open Vary Predict

theorem preciseSeed : Nonempty PreciseSeed := by
  obtain ⟨u⟩ := adviser Comparison.advice
  obtain ⟨v⟩ := picker_available
  let C := logFee u v.toPicker + 2*Predict.budget v.B v.coeff
  have h : 1 ≤ C := (logFee_pos _ _).trans (Nat.le_add_right _ _)
  let z (i : SeedDomain C) : LogCase u v.toPicker :=
    ⟨i.val,i.property.1,i.property.2.1,i.property.2.2.1,
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.le_add_right _ _))).trans i.property.2.2.2⟩
  refine ⟨⟨⟨C,h,fun i => (z i).eval,fun i => (z i).works,?_,?_⟩,?_⟩⟩
  · exact fun i A => Low.mono (log_rank u v (z i) A)
      (Nat.mul_le_mul_right _ (by unfold C; omega))
  · exact LogCase.program (fun w : (i : SeedDomain C) × Word i.val.n => z w.1) (fun w => w.2)
  intro i A
  obtain ⟨Ω,o,b,M,hb,hs,hM,he⟩ := precise_log u v (z i) A
  exact ⟨Ω,o,b,M,hb,hs,fun j => (hM j).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))),he⟩

end PolylogExtractors.ChangeCurve

end

/-! ## Testing an ordered prefix of activations by one low-rank mask -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Hybrid

variable {X Y I U W : Type} {k n m d r t s j : ℕ} {p : Seed}
variable {h v w : ℕ}

theorem seed_fine (S : PreciseSeed) (i : SeedDomain S.C)
    (f : X → Word i.val.n) (g : Y → Word i.val.n) (A : Word i.val.d → Prop) :
    Fine i.val.n (fun x y => A (S.G i (f x + g y))) (i.val.a+2) (S.C*i.val.k) := by
  intro σ τ
  obtain ⟨Ω,o,b,M,hb,hs,hM,he⟩ := S.fine i A
  exact ⟨_,o,b,fun a => (M a).submatrix (f ∘ σ) (g ∘ τ),hb,hs,
    fun a => ((M a).rank_submatrix_le _ _).trans (hM a),fun x y => he (f (σ x)) (g (τ y))⟩

theorem runs_easy [Fintype I] [LinearOrder I]
    (π : Equiv.Perm I) (g : Groups.Test I w) (A : X → Y → Finset I)
    (d : 1 ≤ h) (s : Fintype.card I ≤ 2^h)
    (b : ∀ i, Fine n (fun x y => i ∈ A x y) (h+4) v) :
    Easy n (fun x y => Groups.runs π g (A x y)) (128*h*(h+v+1)) :=
  (Fine.many (fun i x y => Groups.status π g i (i ∈ A x y)) d s
    (fun i => (b i).unary (Groups.status π g i))).congr
      (fun _ _ => (Groups.runs_iff _ _ _).symm)

end PolylogExtractors.ChangeCurve.Hybrid

end

/-! ## Encoding groups using at most one address beyond the sample -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Groups

open Mosaic.Joint
variable {I : Type} [Fintype I] [LinearOrder I] {w : ℕ} {A E : Finset I} {i : I}

omit [Fintype I] [LinearOrder I] in
theorem encode (p : Piece I w) :
    ∃ f : Fin w → Option I, ∀ i, i ∈ p.val ↔ ∃ a, f a = some i := by
  have l : Fintype.card ↥p.val ≤ Fintype.card (Fin w) := by simpa using p.property
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le l
  let f : Fin w → Option I := Function.extend e (fun i => some i.val) (fun _ => none)
  have m (i : p.val) : f (e i) = some i.val := e.injective.extend_apply _ _ _
  refine ⟨f,fun i => ⟨fun h => ⟨_,m ⟨i,h⟩⟩,?_⟩⟩
  rintro ⟨a,s⟩
  by_cases b : a ∈ Set.range e
  · obtain ⟨j,rfl⟩ := b
    rw [m] at s
    exact Option.some.inj s ▸ j.property
  have z : f a = none := Function.extend_apply' _ _ _ b
  rw [z] at s
  contradiction

theorem test_card (I : Type) [Fintype I] (w : ℕ) :
    Fintype.card (Test I w) ≤ (Fintype.card I+1)^(w+1) := by
  choose f h using (encode (I:=I) (w:=w))
  have inj : Function.Injective f := by
    intro a b e
    exact Subtype.ext (Finset.ext fun i => by rw [h,e,h])
  rw [Fintype.card_prod,Fintype.card_option,pow_succ]
  apply Nat.mul_le_mul_right
  simpa using Fintype.card_le_of_injective f inj

end PolylogExtractors.ChangeCurve.Groups

end

/-! ## All candidate addresses in a bucket -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Color

open Hybrid
variable {X Y I J : Type} {n d : ℕ} {T : Wheel n d}

/-- Candidate addresses in one bucket, their substitutions and a common test on reported colors. -/
structure Batch (T : Wheel n d) (I J X Y : Type) where
  /-- Left address of each candidate as a function of the first input. -/
  addr : I → X → Word n
  /-- Right summand shared by all candidates in the bucket. -/
  right : Y → Word n
  /-- Substituted left summand for each candidate and report index. -/
  f : I → J → X → Word n
  /-- Substituted right summand for each candidate and report index. -/
  g : I → J → Y → Word n
  /-- Candidates retained for the given pair of inputs. -/
  active : X → Y → Finset I
  /-- Acceptance condition on one candidate’s list of reported colors. -/
  patternR : (J → Word d) → Prop

namespace Batch
variable (q : Batch T I J X Y)
variable {w : ℕ}

/-- Color of a candidate’s original address after adding the shared right summand. -/
@[expose] def colors (x : X) (y : Y) (i : I) := T.G (q.addr i x + q.right y)
/-- The substituted addresses produce an accepted list of colors. -/
@[expose] def reports (x : X) (y : Y) (i : I) :=
  q.patternR (fun j => T.G (q.f i j x + q.g i j y))

/-- Restrict the batch to a tested group and retain its activation event. -/
@[expose] def group [LinearOrder I] (π : Equiv.Perm I) (g : Groups.Test I w) :
    Scene T ↥g.1.val (↥g.1.val × J) X Y where
  addr i := q.addr i.val
  right := q.right
  f i := q.f i.1.val i.2
  g i := q.g i.1.val i.2
  live x y := Groups.runs π g (q.active x y)
  matchR r i := q.patternR (fun j => r (i,j))

variable [Fintype I] [Fintype J]

/-- Entropy, rank and capacity bounds with distinct active addresses separated from all active
substitutions. -/
structure Valid (A : Finset X) (B : Finset Y) (w h v : ℕ) : Prop where
  left : ∀ i, cap A (q.addr i) T.k
  right : cap B q.right T.k
  room : w + w * Fintype.card J ≤ T.R
  bits : 1 ≤ h
  size : Fintype.card I ≤ 2^h
  rank : 32*(128*h*(h+v+1)+1) ≤ T.ρ+1
  detect : ∀ i, Hybrid.Fine n (fun x y => i ∈ q.active x y) (h+4) v
  separate : ∀ x ∈ A, ∀ y ∈ B, ∀ i ∈ q.active x y, ∀ j ∈ q.active x y,
    (q.addr i x = q.addr j x → i = j) ∧
    ∀ k, q.f j k x + q.g j k y ≠ q.addr i x + q.right y

variable [LinearOrder I] {q} {A : Finset X} {B : Finset Y} {h v : ℕ}

theorem Valid.group (b : q.Valid A B w h v) (π : Equiv.Perm I) (g : Groups.Test I w) :
    (q.group π g).Valid A B := by
  refine ⟨fun i => b.left i.val,b.right,?_,?_,?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_coe]
    exact (Nat.add_le_add g.1.property (Nat.mul_le_mul_right _ g.1.property)).trans b.room
  · exact Easy.screen (runs_easy π g q.active b.bits b.size b.detect) b.rank
  · intro x hx y hy l i j e
    have u := Groups.runs.sub l
    exact Subtype.ext ((b.separate x hx y hy _ (u i.property) _ (u j.property)).1 e)
  intro x hx y hy l i j
  have u := Groups.runs.sub l
  exact (b.separate x hx y hy _ (u i.property) _ (u j.1.property)).2 j.2

end Batch

end PolylogExtractors.ChangeCurve.Color

end

/-! ## The test charge in the full address space -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Color

open Hybrid
variable {X Y I J : Type} {n d : ℕ} {T : Wheel n d}

namespace Batch
variable {q : Batch T I J X Y} {A : Finset X} {B : Finset Y} {w h v : ℕ}
variable [Fintype I] [Fintype J] [LinearOrder I] [Nonempty X] [Nonempty Y]

/-- Group’s color shortfall minus its affine allowance, zero for an inactive test. -/
@[expose] def test (q : Batch T I J X Y) (θ a b : ℝ) (z : Word d)
    (π : Equiv.Perm I) (g : Groups.Test I w) (x : X) (y : Y) :=
  if Groups.runs π g (q.active x y) then Groups.debt a
      (fun i => Scene.point θ z (q.reports x y i) (q.colors x y i))
      (fun i => b*(hit (q.reports x y) i * atom d)) g.1.val else 0

theorem Valid.one (s : q.Valid A B w h v) (θ a b : ℝ) (z : Word d)
    (support : ∀ r, 0 ≤ r → deficit θ r ≤ a + b*r)
    (π : Equiv.Perm I) (g : Groups.Test I w) :
    box A B (q.test θ a b z π g) ≤ (w:ℝ)*(A.card*B.card*(2*T.ε)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (show (Fintype.card ↥g.1.val:ℝ) ≤ w by simpa using (Nat.cast_le (α:=ℝ)).mpr g.1.property)
    (mul_nonneg (by positivity) (mul_nonneg (by norm_num) T.pos.le)))
  refine le_trans ?_ ((s.group π g).debt θ a b z support)
  apply le_of_eq
  unfold box
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  unfold test Groups.debt
  rw [← sum_coe_sort g.1.val,← sum_coe_sort g.1.val]
  rfl

theorem Valid.all (s : q.Valid A B w h v) (θ a b : ℝ) (z : Word d)
    (support : ∀ r, 0 ≤ r → deficit θ r ≤ a + b*r)
    (hw : 1 ≤ w) (π : Equiv.Perm I) :
    box A B (fun x y => ∑ g : Groups.Test I w,
      Groups.wt g * q.test θ a b z π g x y) ≤
      (Fintype.card I+1:ℝ)^(w+1)*((w:ℝ)*(A.card*B.card*(2*T.ε))) := by
  have nn : 0 ≤ (w:ℝ)*(A.card*B.card*(2*T.ε)) :=
    mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by norm_num) T.pos.le))
  have c : (Fintype.card (Groups.Test I w):ℝ) ≤ (Fintype.card I+1:ℝ)^(w+1) := by
    exact_mod_cast Groups.test_card I w
  refine le_trans ?_ (mul_le_mul_of_nonneg_right c nn)
  rw [← nsmul_eq_mul,← card_univ,← sum_const,box]
  simp_rw [sum_comm (s:=B) (t:=univ)]
  rw [sum_comm]
  refine sum_le_sum fun g _ => ?_
  simp only [← mul_sum]
  obtain ⟨l,u⟩ := Groups.wt_bound hw g
  exact (mul_le_mul_of_nonneg_left (s.one θ a b z support π g) l).trans (mul_le_of_le_one_left nn u)

end Batch

end PolylogExtractors.ChangeCurve.Color

end
