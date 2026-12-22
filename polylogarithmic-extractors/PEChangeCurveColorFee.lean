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

/-- Two source tables, substitutions and observation with separate seeds for names and colors. -/
structure Trial where
  /-- Bit length of each summed argument supplied to the seeds. -/
  n : ℕ
  /-- Number of index bits for each of the two source tables. -/
  k : ℕ
  /-- Number of substitutions, including those that may leave the sum unchanged. -/
  t : ℕ
  /-- Width of the joint observation on the original indices. -/
  u : ℕ
  /-- Log rank parameter for predicting the signs of observation levels. -/
  ρ : ℕ
  /-- Width of the first seed word before parsing. -/
  d : ℕ
  /-- Number of color bits produced at each argument. -/
  e : ℕ
  /-- Number of available names for indexing the hash family. -/
  D : ℕ
  /-- Output width of a hash selected by a name. -/
  m : ℕ
  /-- Number of candidate slots available in each bucket. -/
  R : ℕ
  /-- First seed generator whose output determines the hash index. -/
  S : Wheel n d
  /-- Second seed generator assigning colors to original and substituted arguments. -/
  T : Wheel n e
  /-- Parse a raw word from the first generator into a hash index. -/
  parse : Word d → Fin D
  /-- Family of hashes from `n` bits to `m` bits indexed by the selected name. -/
  H : Fin D → Word n → Word m
  /-- Left summand indexed by the first source word. -/
  l : Word k → Word n
  /-- Right summand indexed by the second source word. -/
  r : Word k → Word n
  /-- Left summand after each substitution, indexed by the original first word. -/
  f : Fin t → Word k → Word n
  /-- Right summand after each substitution, indexed by the original second word. -/
  g : Fin t → Word k → Word n
  /-- Joint information disclosed about the original pair of source indices. -/
  obs : Word k → Word k → Word u

namespace Trial

/-- Common index space for the two source tables. -/
abbrev X (q : Trial) := Word q.k
/-- Finite alphabet of indices selecting the hash function. -/
abbrev Name (q : Trial) := Fin q.D
/-- A name paired with the corresponding hash output. -/
abbrev Cell (q : Trial) := q.Name × Word q.m
/-- Observation and reported cells, with `none` marking each unchanged argument. -/
abbrev Label (q : Trial) := Word q.u × (Fin q.t → Option q.Cell)
/-- Report indices carrying a cell in the specified label. -/
abbrev Sites (q : Trial) (j : q.Label) := {i // (j.2 i).isSome}
/-- One color for each report whose argument changed. -/
abbrev Reports (q : Trial) (j : q.Label) := q.Sites j → Word q.e
/-- A label together with colors at its unmarked report indices. -/
abbrev Row (q : Trial) := Σ j, q.Reports j

/-- Extract the reported name and hash at a site carrying a cell. -/
@[expose] def entry (q : Trial) (j : q.Label) (i : q.Sites j) : q.Cell :=
  (j.2 i.val).get i.property

/-- Original sum of the two indexed summands. -/
@[expose] def source (q : Trial) (x y : q.X) := q.l x + q.r y
/-- Sum of the substituted summands for change `i`. -/
@[expose] def changed (q : Trial) (i : Fin q.t) (x y : q.X) := q.f i x + q.g i y
/-- Name parsed from the first generator’s output at a given argument. -/
@[expose] def seed (q : Trial) (z : Word q.n) : q.Name := q.parse (q.S.G z)
/-- Probability of name `s` when the raw seed word is uniform. -/
@[expose] def prob (q : Trial) (s : q.Name) := avg (hit (fun z => q.parse z = s))
/-- Name selected from the original sum of the two inputs. -/
@[expose] def actual (q : Trial) (x y : q.X) := q.seed (q.source x y)
/-- Hash the original left summand under the prescribed name. -/
@[expose] def hash (q : Trial) (s : q.Name) (x : q.X) := q.H s (q.l x)

/-- At every unmarked site the reported name yields the prescribed substituted hash. -/
@[expose] def compatible (q : Trial) (j : q.Label) (x : q.X) :=
  ∀ i : q.Sites j, q.H (q.entry j i).1 (q.f i.val x) = (q.entry j i).2

/-- First indices satisfying the hash constraints of all reported cells. -/
@[expose] def candidates (q : Trial) (j : q.Label) :=
  univ.filter (q.compatible j)

/-- A hash value and a block index within its candidate fiber. -/
abbrev Bucket (q : Trial) (j : q.Label) (s : q.Name) :=
  Column (q.candidates j) (q.hash s) q.R

/-- Packing of candidates into hash buckets with injective decoding at each slot. -/
abbrev Slots (q : Trial) (j : q.Label) (s : q.Name) :=
  Pack (q.candidates j) (q.hash s) q.R

/-- The proposed original name differs from every reported name. -/
@[expose] def clear (q : Trial) (j : q.Label) (s : q.Name) :=
  ∀ i : q.Sites j, s ≠ (q.entry j i).1

/-- Equality markers occur exactly at substitutions preserving the original sum. -/
@[expose] def marks (q : Trial) (j : q.Label) (x y : q.X) :=
  ∀ i, (j.2 i = none ↔ q.changed i x y = q.source x y)

/-- Each unmarked substitution produces the first-seed name specified by the label. -/
@[expose] def names (q : Trial) (j : q.Label) (x y : q.X) :=
  ∀ i : q.Sites j, q.seed (q.changed i.val x y) = (q.entry j i).1

/-- The observation, equality markers and reported names agree with the label. -/
@[expose] def agrees (q : Trial) (j : q.Label) (x y : q.X) :=
  q.obs x y = j.1 ∧ q.marks j x y ∧ q.names j x y

/-- Colors computed at the substituted arguments indexed by the label’s sites. -/
@[expose] def tones (q : Trial) (j : q.Label) (x y : q.X) : q.Reports j :=
  fun i => q.T.G (q.changed i.val x y)

/-- Require agreement on observations, markers, names and colors, leaving hash checks to
`compatible`. -/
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

/-- Correction from the sign of `B` to that of `C` on event `P`. -/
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

/-- Convert sign entries to indicator entries by adding one and halving. -/
@[expose] def bit (A : CM n) := (2:ℂ)⁻¹ • (A + Matrix.of (fun _ _ => 1))
/-- Multiply the indicator matrices entrywise and convert back to conjunction signs. -/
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

/-- Separate pullbacks to `n`-bit words have probabilistic rank ≤ `2^v` at error `1/2^h`. -/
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

/-! # Fine rank for a binary conjunction and a bounded arity list -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Hybrid

variable {X Y I U W : Type} {k n m d r t s j : ℕ} {p : Seed}
variable {A B : X → Y → Prop} {h v w : ℕ}

/-- Log rank allowance for conjoining two tests given two extra precision bits. -/
@[expose] def join (v w : ℕ) := (v+w+1)*2+1

theorem Fine.and (a : Fine n A (h+2) v) (b : Fine n B (h+2) w) :
    Fine n (fun x y => A x y ∧ B x y) h (join v w) := by
  apply (Fine.all (fun i : Bool => if i then A else B) (by simp : Fintype.card Bool ≤ 2)
    (j:=h) (v:=v+w) (n:=n) ?_).congr
  · simp [and_comm]
  intro i
  cases i
  · exact b.mono (by omega) (by omega)
  exact a.mono (by omega) (by omega)

end PolylogExtractors.ChangeCurve.Hybrid

end

/-! ## A disjoint split at the large fibers of one map -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Hybrid

variable {X Y I U W : Type} {k n m d r t s j : ℕ} {p : Seed}

/-- Every remaining fiber has at most this fraction of the original mass. -/
@[expose] def small (k : ℕ) (f : X → Word n) (A R : Finset X) :=
  ∀ u, 2^k * (R.filter (fun x => f x = u)).card ≤ A.card

private theorem count_fibers (A : Finset X) (f : X → Word n) (J : Finset (Word n))
    (b : ∀ t ∈ J, A.card < 2^k * (A.filter (fun x => f x = t)).card) :
    (∑ t ∈ J, (A.filter (fun x => f x = t)).card) ≤ A.card ∧ J.card ≤ 2^k := by
  have a : (∑ t ∈ J, (A.filter (fun x => f x = t)).card) ≤ A.card := by
    refine (sum_le_sum_of_subset (subset_univ J)).trans_eq ?_
    simpa using sum_fiberwise A f (fun _ => (1:ℕ))
  refine ⟨a,?_⟩
  rcases J.eq_empty_or_nonempty with rfl|e
  · simp
  have t := sum_lt_sum_of_nonempty e b
  rw [← mul_sum,sum_const,smul_eq_mul] at t
  exact (Nat.lt_of_mul_lt_mul_right (t.trans_le (Nat.mul_le_mul_left _ a))).le

theorem remove_large (A : Finset X) (f : X → Word n) (w : X → ℝ)
    {U V : ℝ} (u : 0 ≤ U) (v : 0 ≤ V)
    (h : ∀ N : Finset X, N ⊆ A → ∀ i, (∀ x ∈ N, f x = i) →
      |∑ x ∈ N, w x| ≤ N.card*U + V) :
    ∃ R ⊆ A, small k f A R ∧ |∑ x ∈ A, w x| ≤ |∑ x ∈ R, w x| + (A.card*U + 2^k*V) := by
  let M t := A.filter fun x => f x = t
  let J := univ.filter fun t => A.card < 2^k * (M t).card
  let R := A.filter fun x => f x ∉ J
  obtain ⟨s,a⟩ := count_fibers (k := k) A f J (fun _ ht => (mem_filter.mp ht).2)
  refine ⟨R,filter_subset _ _,?_,?_⟩
  · intro i
    by_cases e : i ∈ J
    · have t : R.filter (fun x => f x = i) = ∅ := by
        ext x
        simp only [R,mem_filter,notMem_empty,iff_false]
        exact fun b => b.1.2 (b.2.symm ▸ e)
      simp [t]
    have b : 2^k * (M i).card ≤ A.card := by simpa [J] using e
    exact (Nat.mul_le_mul_left _ (card_le_card
      (filter_subset_filter _ (show R ⊆ A from filter_subset _ _)))).trans b
  have c : ∑ x ∈ A, w x = (∑ x ∈ R, w x) + ∑ t ∈ J, ∑ x ∈ M t, w x := by
    rw [← sum_filter_add_sum_filter_not A (fun x => f x ∈ J) w,add_comm]
    congr 1
    simp only [M,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    simp
  have l (t) (_ : t ∈ J) : |∑ x ∈ M t, w x| ≤ (M t).card*U + V :=
    h _ (filter_subset _ _) _ (fun x hx => (mem_filter.mp hx).2)
  rw [c]
  apply (abs_add_le _ _).trans
  apply add_le_add le_rfl
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum l).trans ?_)
  rw [sum_add_distrib,← sum_mul,sum_const,nsmul_eq_mul,← Nat.cast_sum]
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast s) u)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast a) v)

end PolylogExtractors.ChangeCurve.Hybrid

end

/-! ## The terminal comparison with the first name -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Hybrid.Chart

variable {X Y I : Type} {n d e v r j : ℕ} {S : Wheel n d} {T : Wheel n e}
  {A : Finset X} {B : Finset Y} {q : Chart S I X Y} {D : X → Y → Prop} {E : Finset I}

theorem empty_compare [Fintype I] [Nonempty X] [Nonempty Y] (h : cap A q.l S.k)
    (u : cap B q.r S.k) (s : Fintype.card I ≤ S.R) (c : Screen S.call
      (fun x y => q.context x y ∧ D x y))
    (l : q.excludes D A B) (T : Wheel n e) (b : I → Word e → Prop) :
    |box A B (q.score T ∅ b D)| ≤ A.card * B.card * (2*S.ε) := by
  let F (_ : Y) (a : I → Word d) (z : Word d) :=
    if ∀ i, q.tag i (a i) then hit q.target z else 0
  have w (y : Y) (a : I → Word d) : Weight (F y a) := by
    intro z
    dsimp [F]
    split
    · rw [abs_of_nonneg (hit_bound q.target z).1]
      exact (hit_bound q.target z).2
    simp
  apply compare (p := S.call) h u S.correct s q.f q.g _ c F w
  intro x hx y hy
  unfold Wheel.call
  by_cases mask : D x y
  · have z : ∀ i, q.f i x + q.g i y ≠ q.l x + q.r y := l x hx y hy mask
    by_cases tag : q.core x y
    · unfold core at tag
      simp [score,F,core,slope,origin,colors,atSite,mask,Ne,
        show ∀ i, ¬q.f i x + q.g i y = q.l x + q.r y from z,show ∀ i,
        q.tag i (S.G (q.f i x + q.g i y)) from tag]
    unfold core at tag
    have u : ¬∀ i, q.tag i (S.G (q.f i x + q.g i y)) := tag
    simp [score,F,core,atSite,u,Avg.czero]
  simp [score,mask]

theorem box_unit (F : X → Y → ℝ) (h : ∀ x y, |F x y| ≤ 1) :
    |box A B F| ≤ A.card * B.card := by
  unfold box
  apply (abs_sum_le_sum_abs _ _).trans
  have v (x : X) : |∑ y ∈ B, F x y| ≤ B.card := by
    apply (abs_sum_le_sum_abs _ _).trans
    simpa using sum_le_sum (s := B) (fun y _ => h x y)
  simpa using sum_le_sum (s := A) (fun x _ => v x)

end PolylogExtractors.ChangeCurve.Hybrid.Chart

end

/-! ## Comparison budgets for small or capped subcollections -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Hybrid

variable {X Y I U W : Type} {k n m d r t s j : ℕ} {p : Seed}

variable {A R : Finset X} {B U : Finset Y} {f : X → Word n}

theorem small.capped (h : small (k+j) f A R) :
    cap R f k ∨ (R.card:ℝ) ≤ A.card * (1/2^j) := by
  by_cases a : 2^j*R.card ≤ A.card
  · right
    rw [mul_one_div,le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast a
  left
  intro u
  have e := h u
  rw [add_comm,pow_add,mul_assoc] at e
  exact_mod_cast Nat.le_of_mul_le_mul_left
    (e.trans (le_of_not_ge a)) (by positivity : 0 < 2^j)

/-- Rectangle error budget combining an area term with costs proportional to both side lengths. -/
@[expose] def fee (δ L : ℝ) (A : Finset X) (B : Finset Y) :=
  A.card * B.card * δ + (A.card+B.card)*L

theorem fee_nonneg {δ L : ℝ} (d : 0 ≤ δ) (l : 0 ≤ L) (A : Finset X) (B : Finset Y) :
    0 ≤ fee δ L A B := by unfold fee; positivity

theorem fee_le {δ L : ℝ} (d : 0 ≤ δ) (l : 0 ≤ L)
    (a : R ⊆ A) (b : U ⊆ B) : fee δ L R U ≤ fee δ L A B := by
  have hr : (R.card:ℝ) ≤ A.card := by exact_mod_cast card_le_card a
  have hu : (U.card:ℝ) ≤ B.card := by exact_mod_cast card_le_card b
  unfold fee
  gcongr

theorem short_side (F : X → Y → ℝ) (h : ∀ x y, |F x y| ≤ 1) {δ : ℝ}
    (p : 0 ≤ δ) (a : R ⊆ A) (b : U ⊆ B)
    (r : (R.card:ℝ) ≤ A.card*δ ∨ (U.card:ℝ) ≤ B.card*δ) :
    |box R U F| ≤ A.card*B.card*δ := by
  apply (Chart.box_unit F h).trans
  have hr : (R.card:ℝ) ≤ A.card := by exact_mod_cast card_le_card a
  have hu : (U.card:ℝ) ≤ B.card := by exact_mod_cast card_le_card b
  rcases r with c | c
  · rw [mul_right_comm]
    exact mul_le_mul c hu (by positivity) (by positivity)
  rw [mul_assoc]
  exact mul_le_mul hr c (by positivity) (by positivity)

theorem terminal_short (F : X → Y → ℝ) (h : ∀ x y, |F x y| ≤ 1) (A : Finset X)
    (B : Finset Y) (k : ℕ) (e : ¬ (2^k ≤ A.card ∧ 2^k ≤ B.card)) :
    |box A B F| ≤ (A.card+B.card)*2^k := by
  apply (Chart.box_unit F h).trans
  by_cases t : 2^k ≤ A.card
  · have c : (B.card:ℝ) ≤ 2^k := by exact_mod_cast (le_of_not_ge fun r => e ⟨t,r⟩)
    exact mul_le_mul (by simp) c (by positivity) (by positivity)
  have c : (A.card:ℝ) ≤ 2^k := by exact_mod_cast le_of_not_ge t
  rw [mul_comm]
  exact mul_le_mul (by simp) c (by positivity) (by positivity)

end PolylogExtractors.ChangeCurve.Hybrid

end

/-! ## Removing heavy endpoints of a single color, one side at a time -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Hybrid

variable {X Y I U W : Type} {k n m d r t s j : ℕ} {p : Seed}

/-- The endpoint map is constant throughout the chosen subset. -/
@[expose] def Fixed (A : Finset X) (f : X → Word n) := ∃ z, ∀ x ∈ A, f x = z

theorem remove_both (A : Finset X) (B : Finset Y) (F : X → Y → ℝ)
    (f : X → Word n) (g : Y → Word n) {δ L : ℝ} (d : 0 ≤ δ) (l : 0 ≤ L)
    (single : ∀ R ⊆ A, ∀ U ⊆ B, Fixed R f ∨ Fixed U g → |box R U F| ≤ fee δ L R U)
    (light : ∀ R ⊆ A, ∀ U ⊆ B, small k f A R → small k g B U →
      |box R U F| ≤ ((r:ℝ)+2)*fee δ L A B) :
    |box A B F| ≤ fee (((r:ℝ)+4)*δ) (((r:ℝ)+4)*2^k*L) A B := by
  obtain ⟨R,a,ha,s⟩ := remove_large (k := k) A f (fun x => ∑ y ∈ B, F x y)
    (show 0 ≤ (B.card:ℝ)*δ+L by positivity) (show 0 ≤ (B.card:ℝ)*L by positivity)
    (fun R a z p => by
      apply (single R a B Subset.rfl (.inl ⟨z,p⟩)).trans_eq
      unfold fee
      ring)
  obtain ⟨U,b,hb,t⟩ := remove_large (k := k) B g (fun y => ∑ x ∈ R, F x y)
    (show 0 ≤ (R.card:ℝ)*δ+L by positivity) (show 0 ≤ (R.card:ℝ)*L by positivity)
    (fun U b z p => by
      rw [sum_comm]
      apply (single R a U b (.inr ⟨z,p⟩)).trans_eq
      unfold fee
      ring)
  rw [sum_comm,sum_comm (s := U)] at t
  have j := light R a U b ha hb
  have c : (R.card:ℝ) ≤ A.card := by exact_mod_cast card_le_card a
  have ha' := mul_le_mul_of_nonneg_right c (show 0 ≤ (B.card:ℝ)*δ+2^k*L by positivity)
  have p := sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k))
  have g := mul_nonneg (show 0 ≤ ((r:ℝ)+3)*(A.card+B.card)*L by positivity) p
  unfold box fee at *
  linarith only [s,t,j,ha',g]

end PolylogExtractors.ChangeCurve.Hybrid

end

/-! ## Replacing the color at a site distinct from the other retained sites -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Hybrid.Chart

variable {X Y I : Type} {n d e v r j : ℕ} {S : Wheel n d} {T : Wheel n e}
  {A : Finset X} {B : Finset Y} {q : Chart S I X Y} {D : X → Y → Prop} {E : Finset I}

variable {i : I}

/-- Site `i` has an argument distinct from every argument indexed by `E`. -/
@[expose] def alone (q : Chart S I X Y) (i : I) (E : Finset I) (x : X) (y : Y) :=
  ∀ j ∈ E, q.atSite i x y ≠ q.atSite j x y

/-- Color indicator centered at its uniform mean on `C` with retained tests imposed. -/
@[expose] def fluctuation (q : Chart S I X Y) (T : Wheel n e) (i : I)
    (E : Finset I) (b : I → Word e → Prop) (C : X → Y → Prop) (x : X) (y : Y) :=
  if C x y ∧ q.colors T E b x y then
    hit (b i) (T.G (q.atSite i x y)) - avg (hit (b i))
  else 0

theorem fresh [Nonempty X] [Nonempty Y] (u : cap A (q.f i) T.k)
    (v : cap B (q.g i) T.k) (l : E.card ≤ T.R) (b : I → Word e → Prop)
    (h : Screen T.call D) (a : ∀ x y, D x y → q.alone i E x y) :
    |box A B (q.fluctuation T i E b D)| ≤ A.card * B.card * (2*T.ε) := by
  let w (_ : Y) (z : E → Word e) (r : Word e) :=
    if ∀ j : E, b j (z j) then hit (b i) r else 0
  have hw (y : Y) (z : E → Word e) : Weight (w y z) := by
    intro t
    dsimp [w]
    split
    · rw [abs_of_nonneg (hit_bound (b i) t).1]
      exact (hit_bound (b i) t).2
    simp
  apply compare (p := T.call) u v T.correct (show Fintype.card E ≤ T.R by simpa)
    (fun j => q.f j) (fun j => q.g j) _ h w hw
  intro x _ y _
  unfold Wheel.call
  by_cases r : D x y
  · have d (j : E) : ¬ q.f j x + q.g j y = q.f i x + q.g i y :=
      Ne.symm (a x y r j j.property)
    simp only [fluctuation,w,colors,atSite,r,d,Ne,true_and,
      Subtype.forall]
    rw [ite_eq_left (show ∀ a ∈ E, ¬False by simp)]
    split
    · rfl
    rw [Avg.czero,sub_zero]
  simp [fluctuation,r]

end PolylogExtractors.ChangeCurve.Hybrid.Chart

end

/-! ## Charging equal color arguments to the first repeated position -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Hybrid.Chart

variable {X Y I : Type} {n d e v r j : ℕ} {S : Wheel n d} {T : Wheel n e}
  {A : Finset X} {B : Finset Y} {q : Chart S I X Y} {D : X → Y → Prop} {E : Finset I}

variable [LinearOrder I] {i : I}

/-- Site `j` matches `i` and no earlier member of `E` does. -/
@[expose] def covers (q : Chart S I X Y) (i j : I) (E : Finset I) (x : X) (y : Y) :=
  q.atSite i x y = q.atSite j x y ∧
    ∀ t ∈ E, t < j → q.atSite i x y ≠ q.atSite t x y

theorem alternative (q : Chart S I X Y) (i : I) (E : Finset I) (x : X) (y : Y) :
    q.alone i E x y ∨ ∃ j ∈ E, q.covers i j E x y := by
  let U := E.filter fun j => q.atSite i x y = q.atSite j x y
  by_cases a : U.Nonempty
  · let j := U.min' a
    have h := mem_filter.mp (U.min'_mem a)
    refine Or.inr ⟨j,h.1,h.2,fun t ht lt e => ?_⟩
    exact lt.not_ge (U.min'_le t (mem_filter.mpr ⟨ht,e⟩))
  exact Or.inl (fun t ht e => a ⟨t,mem_filter.mpr ⟨ht,e⟩⟩)

theorem unique_cover {x : X} {y : Y} {u w : I}
    (hu : u ∈ E) (hw : w ∈ E) (a : q.covers i u E x y) (b : q.covers i w E x y) : u = w :=
  le_antisymm (le_of_not_gt (fun e => a.2 w hw e b.1)) (le_of_not_gt (fun e => b.2 u hu e a.1))

/-- Impose the color test at `i` also at the coincident site `j`. -/
@[expose] def merge (b : I → Word e → Prop) (i j t : I) (w : Word e) :=
  b t w ∧ (t = j → b i w)

theorem merge_iff {x : X} {y : Y} {u : I} (hu : u ∈ E)
    (c : q.covers i u E x y) (T : Wheel n e) (b : I → Word e → Prop) :
    q.colors T E (merge b i u) x y ↔ q.colors T (insert i E) b x y := by
  simp only [colors,merge,forall_mem_insert,c.1]
  constructor
  · exact fun h => ⟨(h _ hu).2 rfl,fun j a => (h j a).1⟩
  · exact fun h j a => ⟨h.2 j a,fun r => by subst j; exact h.1⟩

theorem cases_score (q : Chart S I X Y) (T : Wheel n e) (i : I) (E : Finset I)
    (b : I → Word e → Prop) (D : X → Y → Prop) (x : X) (y : Y) :
    q.score T (insert i E) b D x y =
      q.score T (insert i E) b (fun u w => D u w ∧ q.alone i E u w) x y +
      ∑ j ∈ E, q.score T E (merge b i j)
        (fun u w => D u w ∧ q.covers i j E u w) x y := by
  rcases q.alternative i E x y with a|⟨j,u,c⟩
  · rw [sum_eq_zero (fun j h => ?_),add_zero]
    · simp [score,a]
    simp [score,show ¬ q.covers i j E x y from fun e => a j h e.1]
  rw [sum_eq_single_of_mem j u]
  · have r : ¬q.alone i E x y := fun a => a j u c.1
    simp [score,r,c,merge_iff u c]
  intro k hk ne
  simp [score,show ¬q.covers i k E x y from fun e => ne (unique_cover hk u e c)]

end PolylogExtractors.ChangeCurve.Hybrid.Chart

end

/-! # The cost of a first collision or a condition on a single side -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Hybrid.Chart

variable {X Y I : Type} {n d e v r j : ℕ} {S : Wheel n d} {T : Wheel n e}
  {A : Finset X} {B : Finset Y} {q : Chart S I X Y} {D : X → Y → Prop} {E : Finset I}

/-- Log rank allowance for testing isolation or the first matching site. -/
@[expose] def clause (r : ℕ) := both 7 (price r 7)
theorem clause_basic (r : ℕ) : 7 ≤ clause r := by unfold clause both price; omega

theorem pair_easy (q : Chart S I X Y) (i j : I) :
    Easy n (fun x y => q.atSite i x y = q.atSite j x y) 7 := by
  apply (Easy.eq (fun x => q.f i x-q.f j x) (fun y => q.g j y-q.g i y)).congr
  intro x y
  rw [sub_eq_sub_iff_add_eq_add,add_comm (q.g j y)]
  rfl

theorem alone_easy (q : Chart S I X Y) (i : I) (s : E.card ≤ r) :
    Easy n (q.alone i E) (clause r) := by
  apply (Easy.on E _ s (fun j _ => (q.pair_easy i j).neg)).mono
  unfold clause both price
  omega

theorem covers_easy [LinearOrder I] (q : Chart S I X Y) (i j : I) (s : E.card ≤ r) :
    Easy n (q.covers i j E) (clause r) := by
  apply (q.pair_easy i j).and
  refine Easy.on E _ s (fun u _ => ?_)
  by_cases h : u < j
  · simpa [h] using (q.pair_easy i u).neg
  simpa [h] using Easy.constant (X := X) (Y := Y) (n := n) True 7

/-- Log rank bound after appending successive collision tests to a predicate of cost `v`. -/
@[expose] def charge (r v : ℕ) : ℕ → ℕ
  | 0 => v
  | j+1 => both (charge r v j) (clause r)

theorem charge_mono (r v : ℕ) : Monotone (charge r v) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [charge]
  unfold both price
  omega

theorem add_clause {P : X → Y → Prop} (a : Easy n D (charge r v j))
    (b : Easy n P (clause r)) : Easy n (fun x y => D x y ∧ P x y) (charge r v (j+1)) := by
  rw [charge]
  exact a.and b

end PolylogExtractors.ChangeCurve.Hybrid.Chart

end

/-! ## An independent color in a first-name test, including its negative centering term -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Hybrid.Chart

variable {X Y I : Type} {n d e v r j : ℕ} {S : Wheel n d} {T : Wheel n e}
  {A : Finset X} {B : Finset Y} {q : Chart S I X Y} {D : X → Y → Prop} {E : Finset I}

/-- Optionally test the first seed at the original sum against the target. -/
@[expose] def extra (q : Chart S I X Y) (z : Bool) (x : X) (y : Y) :=
  if z then q.target (S.G (q.origin x y)) else True

/-- Combine context, auxiliary event, site conditions and the optional original target test. -/
@[expose] def joint (q : Chart S I X Y) (D : X → Y → Prop) (z : Bool)
    (x : X) (y : Y) :=
  q.context x y ∧ D x y ∧ q.core x y ∧ q.extra z x y

theorem refresh [DecidableEq I] [Nonempty X] [Nonempty Y] {i : I}
    (u : cap A (q.f i) T.k) (v : cap B (q.g i) T.k)
    (l : E.card ≤ T.R) (b : I → Word e → Prop)
    (h : ∀ z, Screen T.call (q.joint D z)) (a : ∀ x y, D x y → q.alone i E x y) :
    |box A B (q.score T (insert i E) b D) -
      avg (hit (b i)) * box A B (q.score T E b D)| ≤
      A.card * B.card * (4*T.ε) := by
  let r z := q.fluctuation T i E b (q.joint D z)
  have w z : |box A B (r z)| ≤ A.card * B.card * (2*T.ε) :=
    fresh u v l b (h z) (fun x y e => a x y e.2.1)
  have e (x : X) (y : Y) :
      q.score T (insert i E) b D x y - avg (hit (b i)) * q.score T E b D x y =
      r true x y - avg (hit q.target) * r false x y := by
    have c : q.colors T (insert i E) b x y ↔ b i (T.G (q.atSite i x y)) ∧ q.colors T E b x y := by
      simp [colors]
    by_cases f : q.context x y ∧ D x y ∧ q.core x y ∧ q.colors T E b x y
    · obtain ⟨j,k,d,t⟩ := f
      by_cases h₁ : q.target (S.G (q.origin x y)) <;>
        by_cases h₂ : b i (T.G (q.atSite i x y)) <;>
        simp [score,r,fluctuation,joint,extra,c,t,d,k,j,slope,hit,h₁,h₂] <;> ring
    have g (z : Bool) : ¬(q.joint D z x y ∧ q.colors T E b x y) :=
      fun h => f ⟨h.1.1,h.1.2.1,h.1.2.2.1,h.2⟩
    have u : ¬(q.context x y ∧ D x y ∧ q.core x y ∧ q.colors T (insert i E) b x y) :=
      fun h => f ⟨h.1,h.2.1,h.2.2.1,(c.mp h.2.2.2).2⟩
    simp [score,r,fluctuation,g,u,f]
  rw [show box A B (q.score T (insert i E) b D) - avg (hit (b i)) * box A B (q.score T E b D) =
      box A B (r true) - avg (hit q.target) * box A B (r false) by
    simp only [box,mul_sum,← sum_sub_distrib,e]]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (avg_hit_bound q.target).1]
  have z := mul_le_of_le_one_left (abs_nonneg (box A B (r false))) (avg_hit_bound q.target).2
  linarith only [w true,w false,z]

end PolylogExtractors.ChangeCurve.Hybrid.Chart

end

/-! ## Two seed budgets for a bounded number of color disclosures -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Hybrid.Chart

variable {X Y I : Type} {n d e v r j : ℕ} {S : Wheel n d} {T : Wheel n e}
  {A : Finset X} {B : Finset Y} {q : Chart S I X Y} {D : X → Y → Prop} {E : Finset I}

/-- Log rank budget for collision conditions, site predicates and the original target during
coloring. -/
@[expose] def rankPrice (r v w : ℕ) :=
  both (charge r v r) (both (price r w) w)

variable [Fintype I] {w : ℕ}

/-- Injective original summands, site limits and rank hypotheses for both seed comparisons. -/
structure Budget (q : Chart S I X Y) (T : Wheel n e) (r v w : ℕ) : Prop where
  left : Function.Injective q.l
  right : Function.Injective q.r
  sites : Fintype.card I ≤ r
  first : r ≤ S.R
  second : r ≤ T.R
  labels : ∀ P : Word d → Prop, Low (fun x y => sign (P (S.G (x+y)))) w
  outer : Accepts S.call q.context (charge r v r)
  inner : Accepts T.call q.context (rankPrice r v w)

theorem Budget.rank (h : q.Budget T r v w) (s : j ≤ r)
    (b : Easy n D (charge r v j)) (z : Bool) :
    Screen T.call (q.joint D z) := by
  have c : Easy n q.core (price r w) := Easy.all
    (fun i x y => q.tag i (S.G (q.atSite i x y))) h.sites
    (fun i σ τ => Low.pre (h.labels (q.tag i)) (q.f i ∘ σ) (q.g i ∘ τ))
  have t : Easy n (q.extra z) w := by
    cases z
    · exact Easy.constant True w
    exact fun σ τ => Low.pre (h.labels q.target) (q.l ∘ σ) (q.r ∘ τ)
  exact h.inner _ ((b.mono (charge_mono r v s)).and (c.and t))

theorem Budget.screen (h : q.Budget T r v w) (s : j ≤ r)
    (b : Easy n D (charge r v j)) : Screen S.call (fun x y => q.context x y ∧ D x y) :=
  h.outer _ (b.mono (charge_mono r v s))

end PolylogExtractors.ChangeCurve.Hybrid.Chart

end

/-! ## A color constraint becomes an ordinary unary test on a fixed endpoint -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Hybrid.Chart

variable {X Y I : Type} {n d e v r j : ℕ} {S : Wheel n d} {T : Wheel n e}
  {A : Finset X} {B : Finset Y} {q : Chart S I X Y} {D : X → Y → Prop} {E : Finset I}

variable [DecidableEq I] {i : I}

omit [DecidableEq I] in
theorem box_congr {F G : X → Y → ℝ} (p : ∀ x ∈ A, ∀ y ∈ B, F x y = G x y) :
    box A B F = box A B G :=
  sum_congr rfl fun x h => sum_congr rfl (p x h)

omit [DecidableEq I] in
theorem fixed_filter {R : Finset X} {U : Finset Y}
    (c : Fixed R (q.f i) ∨ Fixed U (q.g i)) (b : I → Word e → Prop) (T : Wheel n e) :
    ∃ P : X → Y → Prop, Easy n P (clause r) ∧
      ∀ x ∈ R, ∀ y ∈ U, b i (T.G (q.atSite i x y)) ↔ P x y := by
  rcases c with ⟨z,w⟩|⟨z,w⟩
  · refine ⟨_,(Easy.right (fun y => b i (T.G (z+q.g i y)))).mono (clause_basic r),?_⟩
    intro x hx y _
    rw [atSite,w x hx]
  refine ⟨_,(Easy.left (fun x => b i (T.G (q.f i x+z)))).mono (clause_basic r),?_⟩
  intro x _ y hy
  rw [atSite,w y hy]

theorem fixed_score {R : Finset X} {U : Finset Y}
    (c : Fixed R (q.f i) ∨ Fixed U (q.g i)) (b : I → Word e → Prop) (T : Wheel n e)
    (D : X → Y → Prop) (E : Finset I) :
    ∃ P : X → Y → Prop, Easy n P (clause r) ∧
      box R U (q.score T (insert i E) b D) =
        box R U (q.score T E b (fun x y => D x y ∧ P x y)) := by
  obtain ⟨P,h,w⟩ := fixed_filter (r := r) c b T
  refine ⟨P,h,box_congr ?_⟩
  intro x hx y hy
  simp only [score,colors,forall_mem_insert,w x hx y hy]
  congr 1
  exact propext (by tauto)

end PolylogExtractors.ChangeCurve.Hybrid.Chart

end

/-! ## The paired cost of refreshing a unique color and merging repeated colors -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Hybrid.Chart

variable {X Y I : Type} {n d e v r j : ℕ} {S : Wheel n d} {T : Wheel n e}
  {A : Finset X} {B : Finset Y} {q : Chart S I X Y} {D : X → Y → Prop} {E : Finset I}

variable [LinearOrder I] {i : I}

theorem cases_box (q : Chart S I X Y) (T : Wheel n e) (i : I) (E : Finset I)
    (b : I → Word e → Prop) (D : X → Y → Prop) (A : Finset X) (B : Finset Y) :
    box A B (q.score T (insert i E) b D) =
      box A B (q.score T (insert i E) b (fun x y => D x y ∧ q.alone i E x y)) +
      ∑ j ∈ E, box A B (q.score T E (merge b i j)
        (fun x y => D x y ∧ q.covers i j E x y)) := by
  unfold box
  simp only [cases_score q T i E b D,sum_add_distrib]
  congr 1
  rw [sum_comm (s := E)]
  exact sum_congr rfl (fun x _ => sum_comm)

theorem small_colors [Nonempty X] [Nonempty Y]
    (u : cap A (q.f i) T.k) (y : cap B (q.g i) T.k)
    (s : E.card ≤ r) (k : r ≤ T.R)
    (h : ∀ z, Screen T.call (q.joint (fun x y => D x y ∧ q.alone i E x y) z))
    (b : I → Word e → Prop) {δ L : ℝ} (d : 4*T.ε ≤ δ) (l : 0 ≤ L)
    (shorter : ∀ c P, Easy n P (clause r) →
      |box A B (q.score T E c (fun x y => D x y ∧ P x y))| ≤ fee δ L A B) :
    |box A B (q.score T (insert i E) b D)| ≤ ((r:ℝ)+2)*fee δ L A B := by
  have d' := (mul_pos (by norm_num : (0:ℝ) < 4) T.pos).le.trans d
  have a := fee_nonneg d' l A B
  rw [cases_box]
  apply (abs_add_le _ _).trans
  have p := (abs_sum_le_sum_abs _ E).trans
    (sum_le_sum (s := E) fun j _ => shorter (merge b i j) _ (q.covers_easy i j s))
  rw [sum_const,nsmul_eq_mul] at p
  have b₁ := p.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast s : (E.card:ℝ) ≤ r) a)
  let U := fun x y => D x y ∧ q.alone i E x y
  have m := refresh u y (s.trans k) b h (fun _ _ t => t.2)
  have j := shorter b _ (q.alone_easy i s)
  have v : |avg (hit (b i)) * box A B (q.score T E b U)| ≤ fee δ L A B := by
    rw [abs_mul,abs_of_nonneg (avg_hit_bound _).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (avg_hit_bound _).2).trans j
  have g := abs_sub_abs_le_abs_sub (box A B (q.score T (insert i E) b U))
    (avg (hit (b i)) * box A B (q.score T E b U))
  have f : A.card*B.card*(4*T.ε) ≤ fee δ L A B :=
    (mul_le_mul_of_nonneg_left d (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  linarith only [b₁,m,f,g,v]

end PolylogExtractors.ChangeCurve.Hybrid.Chart

end

/-! ## The one-step estimate for removing a retained color -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Hybrid.Chart

variable {X Y I : Type} {n d e v r j : ℕ} {S : Wheel n d} {T : Wheel n e}
  {A : Finset X} {B : Finset Y} {q : Chart S I X Y} {D : X → Y → Prop} {E : Finset I}

variable [LinearOrder I] [Nonempty X] [Nonempty Y] {i : I}

theorem remove (s : E.card ≤ r) (k : r ≤ T.R)
    (h : ∀ z, Screen T.call (q.joint (fun x y => D x y ∧ q.alone i E x y) z))
    (b : I → Word e → Prop) {δ L : ℝ} (d : 4*T.ε ≤ δ) (g : S.ε ≤ δ) (l : 0 ≤ L)
    (shorter : ∀ R ⊆ A, ∀ U ⊆ B, ∀ c P, Easy n P (clause r) →
      |box R U (q.score T E c (fun x y => D x y ∧ P x y))| ≤ fee δ L R U) :
    |box A B (q.score T (insert i E) b D)| ≤
      fee (((r:ℝ)+4)*δ) (((r:ℝ)+4)*2^(T.k+S.a)*L) A B := by
  have d' := S.pos.le.trans g
  apply remove_both A B _ (q.f i) (q.g i) d' l
  · intro R a U h f
    obtain ⟨P,m,z⟩ := fixed_score (r := r) f b T D E
    rw [z]
    exact shorter _ a _ h _ _ m
  intro R a U t u w
  have low : _ := S.pos.le
  have f : A.card * B.card * S.ε ≤ ((r:ℝ)+2)*fee δ L A B := by
    have m : A.card * B.card * S.ε ≤ fee δ L A B :=
      (mul_le_mul_of_nonneg_left g (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    exact m.trans (le_mul_of_one_le_left (fee_nonneg d' l A B) (by linarith))
  rcases u.capped with c|c
  · rcases w.capped with e|e
    · exact (small_colors c e s k h b d l (shorter _ a _ t)).trans
        (mul_le_mul_of_nonneg_left (fee_le d' l a t) (by positivity))
    exact (short_side _ (q.unit _ _ _ _) low a t (Or.inr e)).trans f
  exact (short_side _ (q.unit _ _ _ _) low a t (Or.inl c)).trans f

end PolylogExtractors.ChangeCurve.Hybrid.Chart

end

/-! ## First-name discrepancy retaining every color under arbitrary substitutions -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Hybrid.Chart

variable {X Y I : Type} {n d e v r j : ℕ} {S : Wheel n d} {T : Wheel n e}
  {A : Finset X} {B : Finset Y} {q : Chart S I X Y} {D : X → Y → Prop} {E : Finset I}

/-- Coefficient of rectangle area after retaining `j` color constraints. -/
@[expose] def discrepancy (S : Wheel n d) (T : Wheel n e) (r j : ℕ) : ℝ :=
  ((r:ℝ)+4)^j * (2*S.ε+4*T.ε)

/-- Coefficient of the sum of side lengths after `j` color constraints. -/
@[expose] def rent (S : Wheel n d) (T : Wheel n e) (r j : ℕ) : ℝ :=
  (((r:ℝ)+4)*2^(T.k+S.a))^j * 2^S.k

variable [Fintype I] [LinearOrder I] [Nonempty X] [Nonempty Y] {w : ℕ}

theorem retain_colors (h : q.Budget T r v w) (a : E.card+j ≤ r)
    (p : Easy n D (charge r v j)) (l : q.excludes D A B) (b : I → Word e → Prop) :
    |box A B (q.score T E b D)| ≤
      fee (discrepancy S T r E.card) (rent S T r E.card) A B := by
  induction E using Finset.induction_on generalizing j D b A B with
  | empty =>
    simp only [card_empty,discrepancy,rent,pow_zero,one_mul]
    have z := S.pos
    have k := T.pos
    by_cases c : 2^S.k ≤ A.card ∧ 2^S.k ≤ B.card
    · have d := empty_compare (injective_cap h.left c.1) (injective_cap h.right c.2)
        (h.sites.trans h.first) (h.screen (by omega) p) l T b
      exact d.trans ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (by positivity : 0 ≤ 4*T.ε)) (by positivity)).trans (le_add_of_nonneg_right
          (by positivity)))
    exact (terminal_short _ (q.unit _ _ _ _) A B S.k c).trans
      (le_add_of_nonneg_left (by positivity))
  | @insert i E f ih =>
    rw [card_insert_of_notMem f] at a ⊢
    have u : E.card ≤ r := by omega
    have g := add_clause p (q.alone_easy i u)
    have z := S.pos
    have k := T.pos
    have m : 2*S.ε+4*T.ε ≤ discrepancy S T r E.card :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))
    have d : discrepancy S T r (E.card+1) = ((r:ℝ)+4)*discrepancy S T r E.card := by
      rw [discrepancy,discrepancy,pow_succ',mul_assoc]
    have t : rent S T r (E.card+1) = ((r:ℝ)+4)*2^(T.k+S.a)*rent S T r E.card := by
      rw [rent,rent,pow_succ',mul_assoc]
    rw [d,t]
    apply remove u h.second (h.rank (by omega) g) b
      (by linarith) (by linarith) (by unfold rent; positivity)
    intro R s U y c P w
    exact ih (by omega) (add_clause p w)
      (fun x hx a ha e => l x (s hx) a (y ha) e.1) c

end PolylogExtractors.ChangeCurve.Hybrid.Chart

end

/-! ## A common estimate for the two terms charged by deletion -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Hybrid.Chart

variable {X Y I : Type} {n d e v r j : ℕ} {S : Wheel n d} {T : Wheel n e}
  {A : Finset X} {B : Finset Y} {q : Chart S I X Y} {D : X → Y → Prop} {E : Finset I}

/-- Worst amplification from at most `r` successive color comparisons. -/
@[expose] def factor (r : ℕ) : ℝ := ((r:ℝ)+4)^r
/-- Normalized first-seed error allowance after retaining up to `r` colors. -/
@[expose] def error (r : ℕ) (S : Wheel n d) := 8*factor r*S.ε
/-- Logarithmic size required on each side to absorb the additive comparison costs. -/
@[expose] def space (r : ℕ) (S : Wheel n d) (T : Wheel n e) :=
  S.k + r*(T.k+S.a) + S.a

theorem factor_pos (r : ℕ) : 0 < factor r := by unfold factor; positivity

theorem rent_le (h : j ≤ r) (S : Wheel n d) (T : Wheel n e) :
    rent S T r j ≤ 2^(space r S T) * (factor r * S.ε) := by
  rw [rent,mul_pow,← pow_mul]
  have m : ((r:ℝ)+4)^j ≤ factor r := pow_le_pow_right₀ (by linarith) h
  have u := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.mul_le_mul_left (T.k+S.a) h)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul m u (by positivity) (factor_pos _).le)
    (by positivity : 0 ≤ (2:ℝ)^S.k)).trans_eq
  rw [space,pow_add,pow_add,Wheel.ε,mul_comm (T.k+S.a) r]
  field_simp

theorem price_le (u : j ≤ r) (h : S.a ≤ T.a)
    (x : 2^(space r S T) ≤ A.card) (y : 2^(space r S T) ≤ B.card) :
    fee (discrepancy S T r j) (rent S T r j) A B ≤ A.card * B.card * error r S := by
  have a : T.ε ≤ S.ε :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)
  have p := T.pos
  have q := S.pos
  have m : ((r:ℝ)+4)^j ≤ factor r := pow_le_pow_right₀ (by linarith) u
  have b : discrepancy S T r j ≤ factor r * (6*S.ε) :=
    mul_le_mul m (by linarith only [a]) (by positivity) (factor_pos _).le
  have z := mul_le_mul_of_nonneg_left b (show 0 ≤ (A.card:ℝ)*B.card by positivity)
  have k : 0 ≤ factor r * S.ε := mul_nonneg (factor_pos _).le q.le
  have c := (rent_le u S T).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast x : (2:ℝ)^(space r S T) ≤ A.card) k)
  have d := (rent_le u S T).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast y : (2:ℝ)^(space r S T) ≤ B.card) k)
  unfold fee error
  linarith only [z,mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α := ℝ) B.card),
    mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α := ℝ) A.card)]

end PolylogExtractors.ChangeCurve.Hybrid.Chart

end
