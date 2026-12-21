module

public import PEChangeCurveOutputRank

public section
noncomputable section

/-! # Charging a fixed-index transcript and the selector to the seed entropy -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Predict

open WalshRank hiding Word
variable {n h k v d : ℕ} {P : Word n → Word n → Prop}

open Vary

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

structure Batch (T : Wheel n d) (I J X Y : Type) where
  addr : I → X → Word n
  right : Y → Word n
  f : I → J → X → Word n
  g : I → J → Y → Word n
  active : X → Y → Finset I
  patternR : (J → Word d) → Prop

namespace Batch
variable (q : Batch T I J X Y)
variable {w : ℕ}

@[expose] def colors (x : X) (y : Y) (i : I) := T.G (q.addr i x + q.right y)
@[expose] def reports (x : X) (y : Y) (i : I) :=
  q.patternR (fun j => T.G (q.f i j x + q.g i j y))

@[expose] def group [LinearOrder I] (π : Equiv.Perm I) (g : Groups.Test I w) :
    Scene T ↥g.1.val (↥g.1.val × J) X Y where
  addr i := q.addr i.val
  right := q.right
  f i := q.f i.1.val i.2
  g i := q.g i.1.val i.2
  live x y := Groups.runs π g (q.active x y)
  matchR r i := q.patternR (fun j => r (i,j))

variable [Fintype I] [Fintype J]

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
