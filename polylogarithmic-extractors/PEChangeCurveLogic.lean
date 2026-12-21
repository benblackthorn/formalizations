module

public import PEChangeCurvePacking
import WProductLaw

public section
noncomputable section

/-! # Counting all occupied slots exactly once -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Blocks

variable {X C : Type} [Fintype X] [Fintype C] {A : Finset X} {H : X → C} {R : ℕ}

namespace Pack
variable (p : Pack A H R)

omit [Fintype X] in
theorem sum_slots (f : Column A H R → X → ℝ) :
    (∑ b, ∑ i, if p.filled i b then f b (p.slot i b) else 0) =
      ∑ x : A, f (p.code x).1 x.val := by
  let F (q : Column A H R × Fin R) := f q.1 (p.slot q.2 q.1)
  have a : univ.filter (fun q : Column A H R × Fin R => p.filled q.2 q.1) = univ.image p.code := by
    ext q
    simp [filled]
  have e : (∑ q : Column A H R × Fin R, if p.filled q.2 q.1 then F q else 0) =
    ∑ x : A, f (p.code x).1 x.val := by
    rw [← sum_filter,a,sum_image p.inj.injOn]
    exact sum_congr rfl fun x _ => by rw [show F (p.code x) =
      f (p.code x).1 (p.slot (p.code x).2 (p.code x).1) from rfl,p.inverse]
  rw [Fintype.sum_prod_type] at e
  exact e

omit [Fintype X] in
theorem hash_sum (f : C → X → ℝ) :
    (∑ b, ∑ i, if p.filled i b then f b.1 (p.slot i b) else 0) =
      ∑ x ∈ A, f (H x) x := by
  rw [← sum_coe_sort A]
  simpa only [p.aligns] using p.sum_slots (fun b x => f b.1 x)

omit [Fintype X] in
theorem cell_sum (c : C) (f : X → ℝ) :
    (∑ b : Column A H R, if b.1 = c then
       ∑ i, if p.filled i b then f (p.slot i b) else 0
      else 0) = ∑ x ∈ A, if H x = c then f x else 0 := by
  refine Eq.trans ?_ (p.hash_sum (fun j x => if j = c then f x else 0))
  refine sum_congr rfl fun b _ => ?_
  by_cases a : b.1 = c <;> simp [a]

end Pack

end PolylogExtractors.ChangeCurve.Blocks

end

/-! ## An experiment with two jointly computed seeds -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve

open Hybrid Blocks

structure Trial where
  n : ℕ
  k : ℕ
  t : ℕ
  u : ℕ
  ρ : ℕ
  d : ℕ
  e : ℕ
  D : ℕ
  m : ℕ
  R : ℕ
  S : Wheel n d
  T : Wheel n e
  parse : Word d → Fin D
  H : Fin D → Word n → Word m
  l : Word k → Word n
  r : Word k → Word n
  f : Fin t → Word k → Word n
  g : Fin t → Word k → Word n
  obs : Word k → Word k → Word u

namespace Trial

abbrev X (q : Trial) := Word q.k
abbrev Name (q : Trial) := Fin q.D
abbrev Cell (q : Trial) := q.Name × Word q.m
abbrev Label (q : Trial) := Word q.u × (Fin q.t → Option q.Cell)
abbrev Sites (q : Trial) (j : q.Label) := {i // (j.2 i).isSome}
abbrev Reports (q : Trial) (j : q.Label) := q.Sites j → Word q.e
abbrev Row (q : Trial) := Σ j, q.Reports j

@[expose] def entry (q : Trial) (j : q.Label) (i : q.Sites j) : q.Cell :=
  (j.2 i.val).get i.property

@[expose] def source (q : Trial) (x y : q.X) := q.l x + q.r y
@[expose] def changed (q : Trial) (i : Fin q.t) (x y : q.X) := q.f i x + q.g i y
@[expose] def seed (q : Trial) (z : Word q.n) : q.Name := q.parse (q.S.G z)
@[expose] def prob (q : Trial) (s : q.Name) := avg (hit (fun z => q.parse z = s))
@[expose] def actual (q : Trial) (x y : q.X) := q.seed (q.source x y)
@[expose] def hash (q : Trial) (s : q.Name) (x : q.X) := q.H s (q.l x)

@[expose] def compatible (q : Trial) (j : q.Label) (x : q.X) :=
  ∀ i : q.Sites j, q.H (q.entry j i).1 (q.f i.val x) = (q.entry j i).2

@[expose] def candidates (q : Trial) (j : q.Label) :=
  univ.filter (q.compatible j)

abbrev Bucket (q : Trial) (j : q.Label) (s : q.Name) :=
  Column (q.candidates j) (q.hash s) q.R

abbrev Slots (q : Trial) (j : q.Label) (s : q.Name) :=
  Pack (q.candidates j) (q.hash s) q.R

@[expose] def clear (q : Trial) (j : q.Label) (s : q.Name) :=
  ∀ i : q.Sites j, s ≠ (q.entry j i).1

@[expose] def marks (q : Trial) (j : q.Label) (x y : q.X) :=
  ∀ i, (j.2 i = none ↔ q.changed i x y = q.source x y)

@[expose] def names (q : Trial) (j : q.Label) (x y : q.X) :=
  ∀ i : q.Sites j, q.seed (q.changed i.val x y) = (q.entry j i).1

@[expose] def agrees (q : Trial) (j : q.Label) (x y : q.X) :=
  q.obs x y = j.1 ∧ q.marks j x y ∧ q.names j x y

@[expose] def tones (q : Trial) (j : q.Label) (x y : q.X) : q.Reports j :=
  fun i => q.T.G (q.changed i.val x y)

@[expose] def matchesRow (q : Trial) (j : q.Label) (β : q.Reports j) (x y : q.X) :=
  q.agrees j x y ∧ q.tones j x y = β

end Trial

end PolylogExtractors.ChangeCurve

end

/-! ## The rank cost of correcting one fallback answer -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Predict

open WalshRank hiding Word
variable {n h k v d : ℕ} {P : Word n → Word n → Prop}

variable {B C : Word n → Word n → Prop}

theorem scale_rank (A : CM n) (c : ℂ) : (c • A).rank ≤ A.rank := by
  by_cases h : c = 0
  · simp [h]
  exact (Matrix.rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero h)).le

@[expose] def delta (B C P : Word n → Word n → Prop) : Table n :=
  fun x y => if P x y then Test C x y - Test B x y else 0

theorem correct {ε : ℝ} (A : Exact B d) (D : Exact C d)
    (e : PRank (Test P) (2^v) ε) :
    PRank (delta B C P) (2^(v+1+(d+1))) ε := by
  obtain ⟨Ω,inst,p,M,hp,hs,hM,he⟩ := e
  let J : CM n := Matrix.of fun _ _ => 1
  let L := liftTable (Test C) + (-1:ℂ) • liftTable (Test B)
  let W i := (2:ℂ)⁻¹ • ((M i + J).hadamard L)
  refine ⟨Ω,inst,p,W,hp,hs,?_,?_⟩
  · intro i
    have a : J.rank ≤ 1 := rank_const_le 1
    have r : L.rank ≤ 2^(d+1) := by
      rw [pow_succ,mul_two]
      exact (rank_add_le _ _).trans (Nat.add_le_add D ((scale_rank _ _).trans A))
    have t : (M i + J).rank ≤ 2^(v+1) := by
      rw [pow_succ,mul_two]
      exact (rank_add_le _ _).trans
        (Nat.add_le_add (hM i) (a.trans (Nat.one_le_pow _ _ (by decide))))
    rw [pow_add]
    exact (scale_rank _ _).trans ((rank_hadamard_le _ _).trans (Nat.mul_le_mul t r))
  intro x y
  refine le_trans (sum_le_sum fun i _ => ?_) (he x y)
  by_cases u : M i x y = (Test P x y : ℂ)
  · have c : W i x y = (delta B C P x y : ℂ) := by
      change (2:ℂ)⁻¹ * ((M i x y + 1) *
        ((Test C x y:ℂ)+(-1:ℂ)*(Test B x y:ℂ))) = _
      rw [u]
      by_cases g : P x y <;> simp [delta,Test,sign,g]
      ring
    simp [c,u]
  rw [ite_eq_right u]
  split
  · exact hp i
  exact le_rfl

end PolylogExtractors.ChangeCurve.Predict

end

/-! ## The multilinear conjunction on a fixed list of predictions -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Predict

open WalshRank hiding Word
variable {n h k v d : ℕ} {P : Word n → Word n → Prop}

variable {I : Type} [Fintype I]

@[expose] def bit (A : CM n) := (2:ℂ)⁻¹ • (A + Matrix.of (fun _ _ => 1))
@[expose] def meet (A : I → CM n) : CM n :=
  (2:ℂ) • Matrix.of (fun x y => ∏ i, bit (A i) x y) + Matrix.of (fun _ _ => -1)

theorem meet_rank (A : I → CM n) (m : ∀ i, (A i).rank ≤ 2^v) (e : Fintype.card I ≤ h) :
    (meet A).rank ≤ 2^((v+1)*h+1) := by
  have a (i : I) : (bit (A i)).rank ≤ 2^(v+1) := by
    rw [pow_succ,mul_two]
    exact (scale_rank _ _).trans ((rank_add_le _ _).trans
      (Nat.add_le_add (m i) ((rank_const_le _).trans (Nat.one_le_pow _ _ (by decide)))))
  have b : ∏ i, (bit (A i)).rank ≤ 2^((v+1)*h) := by
    refine (prod_le_prod (s := univ) (fun i _ => a i)).trans ?_
    rw [prod_const,card_univ,pow_mul]
    exact Nat.pow_le_pow_right (by positivity) e
  rw [pow_succ,mul_two]
  exact (rank_add_le _ _).trans (Nat.add_le_add
    ((scale_rank _ _).trans ((rank_entrywise_prod_le univ (fun i => bit (A i))).trans b))
    ((rank_const_le _).trans (Nat.one_le_pow _ _ (by decide))))

theorem meet_correct (A : I → CM n) (f : I → Word n → Word n → Prop)
    (x y : Word n) (e : ∀ i, A i x y = (Test (f i) x y : ℂ)) :
    meet A x y = (sign (∀ i, f i x y) : ℂ) := by
  have w (i : I) : bit (A i) x y = if f i x y then 1 else 0 := by
    change (2:ℂ)⁻¹*(A i x y+1) = _
    rw [e]
    by_cases h : f i x y <;> norm_num [Test,sign,h]
  change 2*(∏ i, bit (A i) x y) + -1 = _
  by_cases h : ∀ i, f i x y
  · norm_num [w,sign,h]
  obtain ⟨i,q⟩ := not_forall.mp h
  rw [prod_eq_zero (mem_univ i) (by simp [w,q])]
  norm_num [sign,h]

end PolylogExtractors.ChangeCurve.Predict

end

/-! ## A union bound on all errors of the multilinear conjunction -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Predict

open WalshRank hiding Word
variable {n h k v d : ℕ} {P : Word n → Word n → Prop}

theorem predict_meet {I : Type} [Fintype I] (f : I → Word n → Word n → Prop)
    (s : Fintype.card I ≤ k) (p : ∀ i, PRank (Test (f i)) (2^v) ((2:ℝ)^(k+h))⁻¹) :
    PRank (Test (fun x y => ∀ i, f i x y)) (2^((v+1)*k+1)) ((2:ℝ)^h)⁻¹ := by
  choose Ω inst b M hb hs hM he using p
  let w := fun t : (∀ i, Ω i) => ∏ i, b i (t i)
  have hw (t) : 0 ≤ w t := prod_nonneg fun i _ => hb i _
  refine ⟨_,inferInstance,w,fun t => meet (fun i => M i (t i)),hw,?_,
    fun t => meet_rank _ (fun i => hM i (t i)) s,?_⟩
  · unfold w
    rw [← Fintype.prod_sum b]
    simp [hs]
  intro x y
  let good i (a : Ω i) := M i a x y = (Test (f i) x y : ℂ)
  let fail i (t : ∀ i, Ω i) := if good i (t i) then 0 else w t
  have pos (i : I) (t) : 0 ≤ fail i t := by
    unfold fail
    split
    · exact le_rfl
    exact hw _
  apply le_trans (b := ∑ t, ∑ i, fail i t)
  · refine sum_le_sum fun t _ => ?_
    by_cases h : ∀ i, good i (t i)
    · rw [ite_eq_left (meet_correct _ f x y h)]
      exact sum_nonneg fun i _ => pos i _
    obtain ⟨i,u⟩ := not_forall.mp h
    apply le_trans _ (single_le_sum (f := fun j => fail j t)
      (fun j _ => pos j t) (mem_univ i))
    rw [show fail i t = w t from ite_eq_right u]
    split
    · exact hw _
    exact le_rfl
  have e (i) : ∑ t, fail i t ≤ ((2:ℝ)^(k+h))⁻¹ :=
    (product_rejection b hs i (good i)).le.trans (he i x y)
  rw [sum_comm]
  refine (sum_le_sum (s := univ) (fun i _ => e i)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,pow_add,mul_inv,← mul_assoc]
  apply mul_le_of_le_one_left (by positivity)
  rw [← div_eq_mul_inv,div_le_one (by positivity)]
  exact_mod_cast s.trans Nat.lt_two_pow_self.le

end PolylogExtractors.ChangeCurve.Predict

end

/-! ## Prescribed errors for the atoms in each activation test -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Hybrid

variable {X Y I U W : Type} {k n m d r t s j : ℕ} {p : Seed}

open Predict
variable {A B : X → Y → Prop} {v u h m' : ℕ}

@[expose] def Fine (n : ℕ) (A : X → Y → Prop) (h v : ℕ) :=
  ∀ (σ : Word n → X) (τ : Word n → Y),
    WalshRank.PRank (Predict.Test (fun x y => A (σ x) (τ y))) (2^v) ((2:ℝ)^h)⁻¹

theorem Fine.mono (a : Fine n A h v) (b : m' ≤ h) (c : v ≤ u) :
    Fine n A m' u := by
  intro σ τ
  obtain ⟨Ω,o,p,M,hp,hs,hM,he⟩ := a σ τ
  exact ⟨_,o,p,M,hp,hs,fun i => (hM i).trans (Nat.pow_le_pow_right (by decide) c),
    fun x y => (he x y).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) b))⟩

theorem Easy.fine (a : Easy n A v) (g : 1 ≤ h) :
    Fine n A h ((v+1)*(32*h)) := fun σ τ => amplify_rank (a σ τ) g

theorem Fine.neg (a : Fine n A h v) : Fine n (fun x y => ¬ A x y) h v := by
  intro σ τ
  obtain ⟨Ω,o,p,M,hp,hs,hM,he⟩ := a σ τ
  refine ⟨Ω,o,p,fun i => (-1:ℂ) • M i,hp,hs,
    fun i => (scale_rank _ _).trans (hM i),?_⟩
  intro x y
  have b : Predict.Test (fun x y => ¬A (σ x) (τ y)) x y =
      - Predict.Test (fun x y => A (σ x) (τ y)) x y := by
    by_cases u : A (σ x) (τ y) <;> simp [Predict.Test,sign,u]
  simp only [b,neg_one_smul,Matrix.neg_apply,Complex.ofReal_neg,neg_inj]
  exact he x y

theorem Fine.level [Finite Y] {z ρ : ℕ} (s : 4 ≤ z) (l : z ≤ h)
    (p : LevelTest (fun x y => sign (A x y)) ρ z) :
    Fine n A h (32*(ρ+1)*h) := by
  intro σ τ
  have b := Lift.Weighted.amplify s l (JointCells.pull_level p σ τ)
  rw [one_div] at b
  exact b

theorem Fine.all [Fintype I] (P : I → X → Y → Prop) (s : Fintype.card I ≤ r)
    (h : ∀ i, Fine n (P i) (r+j) v) :
    Fine n (fun x y => ∀ i, P i x y) j ((v+1)*r+1) :=
  fun σ τ => predict_meet (fun i x y => P i (σ x) (τ y)) s (fun i => h i σ τ)

theorem Fine.many [Fintype I] (P : I → X → Y → Prop) (d : 1 ≤ h)
    (s : Fintype.card I ≤ 2^h) (b : ∀ i, Fine n (P i) (h+4) v) :
    Easy n (fun x y => ∀ i, P i x y) (128*h*(h+v+1)) :=
  fun σ τ => Predict.many (fun i x y => P i (σ x) (τ y)) d s (fun i => b i σ τ)

end PolylogExtractors.ChangeCurve.Hybrid

end

/-! ## Precomposing status predicates at fixed accuracy -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Hybrid

variable {X Y I U W : Type} {k n m d r t s j : ℕ} {p : Seed}
variable {A B : X → Y → Prop} {h v : ℕ}

theorem Fine.congr (a : Fine n A h v) (e : ∀ x y, A x y ↔ B x y) : Fine n B h v := by
  rwa [show B = A by funext x y; exact propext (e x y).symm]

theorem Fine.constant (b : Prop) (h v : ℕ) :
    Fine n (fun (_ : X) (_ : Y) => b) h v :=
  fun _ _ => Predict.exact_rank
    (Predict.exact_protocol (fun _ => ()) (fun _ _ => b)
      (by simpa using Nat.one_le_pow v 2 (by decide))) h

theorem Fine.sub (a : Fine n A h v) (σ : U → X) (τ : W → Y) :
    Fine n (fun x y => A (σ x) (τ y)) h v := fun f g => a (σ ∘ f) (τ ∘ g)

theorem Fine.unary (a : Fine n A h v) (P : Prop → Prop) :
    Fine n (fun x y => P (A x y)) h v := by
  by_cases t : P True <;> by_cases f : P False
  · apply (Fine.constant True h v).congr
    intro x y
    by_cases q : A x y <;> simp [q,t,f]
  · apply a.congr
    intro x y
    by_cases q : A x y <;> simp [q,t,f]
  · apply a.neg.congr
    intro x y
    by_cases q : A x y <;> simp [q,t,f]
  · apply (Fine.constant False h v).congr
    intro x y
    by_cases q : A x y <;> simp [q,t,f]

end PolylogExtractors.ChangeCurve.Hybrid

end
