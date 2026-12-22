module

public import PECodecSpecFile

public section
noncomputable section

open PolylogExtractors.Mosaic renaming test_map → test_label

/-! # Uniform programs from the four numerical parameters -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Spec
open JointCells
variable {I : Type} {N : I → ℕ} {V : I → ℕ → ℕ} {p : I → Params}
    {A : ℕ} {kit : Kit A}

namespace File
variable (z : File N V p) (w : ∀ i, Room A (cost kit) (p i))
include z

theorem pair {l : I → ℕ} {x y : (i : I) → Word (l i)}
    (u : Has N V x) (v : Has N V y) : Has N V (fun i => padded (w i) (x i) (y i)) := by
  have f := (Program.extract u z.n (.const 0)).concat (Program.extract v z.n (.const 0)) z.n
  have t := f.extract (z.n.add z.n) (.const 0)
  let E := z.field.degree
  exact kit.call (fun i => seed (w i)) (z.n.add z.n) z.width ((Small.const 16).mul z.tag)
    (E.add (E.add E)) (.const 1) (.const 0) (z := fun i =>
      window ((p i).n+(p i).n) 0 (Fin.append (window (p i).n 0 (x i)) (window (p i).n 0 (y i)))) t

theorem circuit : Salt.Circuit N V (p := fun i => format (w i)) (fun i => j (p i))
    (fun i => padded (w i)) (fun i => check (w i)) where
  toSizes := (z.all w).toSizes
  field := z.field
  gen := z.pair w
  tag u v := Program.extract (z.pair w u v) (z.all w).a (.const 0)

theorem gates (ha : 1 ≤ A) :
    Gates N V (p := fun i => format (w i)) (fun i => box (w i) ha) :=
  Salt.gates (z.all w) (z.circuit w) (fun i => Eq.refl (e (p i))) (fun i => valid (w i) ha)

end File
end Spec

end PolylogExtractors.SplitState

end

/-! ## Concrete maps and their tape bijection -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Spec
open JointCells
variable {I : Type} {N : I → ℕ} {V : I → ℕ → ℕ} {p : I → Params}
    {A : ℕ} {kit : Kit A}

variable {t : Params} (w : Room A (cost kit) t) (ha : 1 ≤ A)

/-- Layout using 4h auxiliary message bits to convert between external shares and structured
states. -/
@[expose] def layouts (w : Room A (cost kit) t) : Layout (format w) t.n t.m (4*h t)
    (4*h t+(format w).length) := (format w).layout (ambient w) rfl

/-- Encode with 4h auxiliary random bits followed by the machine tape. -/
@[expose] def encoder (w : Room A (cost kit) t) (ha : 1 ≤ A) : Encoder t.n t.m
    (4*h t+(format w).length) := (layouts w).encode (box w ha)

/-- Decode both shares and discard the 4h auxiliary bits on success. -/
@[expose] def decoder (w : Room A (cost kit) t) (ha : 1 ≤ A) : Decoder t.n t.m :=
  (layouts w).decode (box w ha)

theorem exact_tape : Exact (encoder w ha) (decoder w ha) := (layouts w).bijective (box w ha)

theorem encode_program (z : File (fun i => (p i).n) V p) (w : ∀ i, Room A (cost kit) (p i))
    {u : (i : I) → Word (p i).m} {r : (i : I) → Word (4*h (p i)+(format (w i)).length)}
    (U : Has (fun i => (p i).n) V u) (R : Has (fun i => (p i).n) V r) :
    Program (fun i => (p i).n) V (fun i => pack (encoder (w i) ha (u i) (r i))) :=
  Gates.encoder (p := fun i => format (w i)) (f := fun i => 4*h (p i))
    (fun i => ambient (w i)) (fun _ => rfl) (z.gates w ha) U R z.payload
    ((Small.const 4).mul z.width)

theorem decode_program (z : File (fun i => (p i).n) V p) (w : ∀ i, Room A (cost kit) (p i))
    {x y : (i : I) → Word (p i).n}
    (X : Has (fun i => (p i).n) V x) (Y : Has (fun i => (p i).n) V y) :
    Program (fun i => (p i).n) V (fun i => answer (decoder (w i) ha (x i,y i))) :=
  Gates.decoder (p := fun i => format (w i)) (f := fun i => 4*h (p i))
    (m := fun i => (p i).m) (fun i => ambient (w i)) (fun _ => rfl) (z.gates w ha) X Y z.payload

end Spec

end PolylogExtractors.SplitState

end

/-! ## Loading the two input words after the numerical parameters -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Spec
open JointCells
variable {I : Type} {N : I → ℕ} {V : I → ℕ → ℕ} {p : I → Params}
    {A : ℕ} {kit : Kit A}

/-- The numerical parameters can also be computed in a larger register file. -/
@[expose] def Loads (p : I → Params) (L : I → List ℕ) :=
  ∀ {Y : Type} (f : Y → I) (extra : Y → List ℕ),
    File (fun y => (p (f y)).n) (fun y => registers (L (f y) ++ extra y)) (fun y => p (f y))

theorem loaded {c : ℕ} {L : I → List ℕ} (sz : ∀ i, (L i).length = c)
    {m l : I → ℕ} (x : (i : I) → Word (l i)) (y : (i : I) → Word (m i))
    (u : Bounded N l) (v : Bounded N m) :
    let V := fun i => registers (L i ++ [number (x i),number (y i)])
    Has N V x ∧ Has N V y := by
  refine ⟨Program.reg c (fun i => ?_) (u.word x), Program.reg (c+1) (fun i => ?_) (v.word y)⟩
  · rw [registers,List.getElem?_append_right (by rw [sz]),sz,Nat.sub_self]
    rfl
  rw [registers,List.getElem?_append_right (by rw [sz];omega),sz,Nat.add_sub_cancel_left]
  rfl

theorem ordinary (w : ∀ i, Room A (cost kit) (p i)) : Loads p (fun i => (p i).args) := by
  intro Y f extra
  have e := Bounded.self (fun y => (p (f y)).n)
  refine ⟨Small.reg 0 (fun _ => rfl) e,Small.reg 1 (fun _ => rfl) (e.of_le ?_),
    Small.reg 2 (fun _ => rfl) (e.of_le ?_),Small.reg 3 (fun _ => rfl) (e.of_le ?_)⟩
  · exact fun y => (Nat.le_add_right _ _).trans (w (f y)).2.2.1.le
  · exact fun y => (Nat.le_add_left _ _).trans (w (f y)).2.2.1.le
  intro y
  have t := (dominates (w (f y))).trans (gap_le _)
  unfold v at t
  omega

end Spec

end PolylogExtractors.SplitState

end

/-! ## A single encoder and decoder across the admissible lengths -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Spec
open JointCells
variable {I : Type} {N : I → ℕ} {V : I → ℕ → ℕ} {p : I → Params}
    {A : ℕ} {kit : Kit A}

theorem family {c : ℕ} {L : I → List ℕ}
    (ha : 1 ≤ A) (w : ∀ i, Room A (cost kit) (p i)) (z : Loads p L)
    (sz : ∀ i, (L i).length = c)
    {goal : (i : I) → {l : ℕ} → Encoder (p i).n (p i).m l →
      Decoder (p i).n (p i).m → Prop}
    (cert : ∀ i, goal i (encoder (w i) ha) (decoder (w i) ha)) :
    Family p L goal := by
  let s i := 4*h (p i)+(format (w i)).length
  have base := (z id (fun _ => [])).tapes w
  simp only [id_eq,List.append_nil] at base
  refine ⟨s,fun i => encoder (w i) ha,fun i => decoder (w i) ha,cert,base.b,base.p,?_,?_⟩
  · let Y := (i : I) × Word (p i).m × Word (s i)
    let a (t : Y) := t.2.1
    let r (t : Y) := t.2.2
    let f := fun t : Y => t.1
    have u := z f (fun t => [number (a t),number (r t)])
    obtain ⟨x,y⟩ := loaded (N := fun t => (p (f t)).n) (L := fun t => L (f t))
      (fun t => sz (f t)) a r u.payload.b (u.tapes (fun t => w (f t))).b
    exact encode_program ha u (fun t => w (f t)) x y
  let Y := (i : I) × WordPair (p i).n
  let f := fun t : Y => t.1
  let a (t : Y) := t.2.1
  let b (t : Y) := t.2.2
  have u := z f (fun t => [number (a t),number (b t)])
  obtain ⟨x,y⟩ := loaded (N := fun t => (p (f t)).n) (L := fun t => L (f t))
    (fun t => sz (f t)) a b u.n.b u.n.b
  exact decode_program ha u (fun t => w (f t)) x y

end Spec

end PolylogExtractors.SplitState

end

/-! ## The one-report distribution for the implemented programs -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Code

theorem works (p : Params) {t : ℕ} {E : Encoder p.n p.m t} {D : Decoder p.n p.m}
    {δ : ℝ} (q : Exact E D) (a : Screen E D p.ℓ δ) (e : δ ≤ 1/(2:ℝ)^p.b) :
    Works p E D := by
  refine ⟨q.correct,q.uniform,?_⟩
  intro L l f g z
  refine (tv_view (E := E) (R := view D L f g) (δ := δ) z ?_).trans e
  intro U h
  exact a (Budget.protocol l) (fun x => (f x,g x)) (fun t r => U (t,r))
    (fun _ _ => h.unit _) z

end Code

namespace Spec
open JointCells
variable {A : ℕ} {kit : Kit A} {p : Params} (w : Room A (cost kit) p) (ha : 1 ≤ A)

/-- Decompose the constructed key into a shared field draw and two local evaluations. -/
@[expose] def parts (w : Room A (cost kit) p) (ha : 1 ≤ A) : Machine.Split (box w ha) :=
  Salt.decompose (p := format w) (j := j p) (A := A) (a := kit) (h := h p) (v := v p)
    rfl (padded w (l := (format w).q)) (valid w ha) (check w)

theorem tiny (p : Params) : 105*(1/(2:ℝ)^v p) ≤ 1/(2:ℝ)^p.b := by
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have h : 105 ≤ (2:ℝ)^(scale p.n) :=
    (show 105 ≤ (2:ℝ)^20 by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) (by unfold scale; omega))
  rw [v,pow_add,mul_comm]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem screened : Code.Screen (encoder w ha) (decoder w ha) p.ℓ (105*(1/(2:ℝ)^v p)) :=
  (layouts w).screen (parts w ha) (primed w ha)

theorem works : Works p (encoder w ha) (decoder w ha) :=
  Code.works p (exact_tape w ha) (screened w ha) (tiny p)

theorem single (ha : 1 ≤ A) (kit : Kit A) :
    Family (fun i : Requests A (cost kit) => i.val) (fun i => i.val.args)
      (fun i => Works i.val) :=
  family ha (fun i => i.property) (ordinary (fun i => i.property)) (c := 4)
    (fun _ => rfl) (fun _ => works _ ha)

end Spec

end PolylogExtractors.SplitState

end

/-! ## Testing a message after a one-way transmission -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

variable {n m a b ℓ : ℕ}

/-- Dropping and then restoring the first bit returns the same word. -/
theorem prepend_rest (w : Word (a+1)) :
    prepend (w 0) (fun i => w i.succ) = w := by
  funext i
  cases i using Fin.cases <;> rfl

/-- The left party alone can send any word within its budget. -/
theorem Protocol.speak (f : Word n → Word a) :
    Protocol (n := n) a b (fun s => (f s.1, 0)) := by
  induction a with
  | zero =>
    have e : f = fun _ => 0 := by
      funext x i
      exact Fin.elim0 i
    rw [e]
    exact .stop
  | succ a ih =>
    let t : Word n → Word a := fun x i => f x i.succ
    have h := Protocol.left (fun x => f x 0) (fun _ s => (t s.1, (0 : Word b)))
      (fun _ => ih t)
    simpa only [t, prepend_rest] using h

/-- First the right sends a label. Then the left sends an arbitrary
    function of this label and its own state. -/
theorem Protocol.respond (g : Word n → Word b) (f : Word b → Word n → Word a) :
    Protocol (n := n) a b (fun s => (f (g s.2) s.1, g s.2)) := by
  induction b with
  | zero =>
    have e : g = fun _ => 0 := by
      funext x i
      exact Fin.elim0 i
    rw [e]
    exact .speak (f 0)
  | succ b ih =>
    let t : Word n → Word b := fun y i => g y i.succ
    have h := Protocol.right (fun y => g y 0)
      (fun c s => (f (prepend c (t s.2)) s.1, t s.2))
      (fun c => ih t (fun w => f (prepend c w)))
    simpa only [t, prepend_rest] using h

section Laws

variable {S T : Type} [Fintype S] [Fintype T]

theorem label_mass {p : S → ℝ} (hp : Source p 0) (L : S → T) :
    ∑ t, marginalLaw p L t = 1 := by
  simpa only [mul_one, hp.2.1] using test_label p L (fun _ => 1)

/-- Each event or randomized test costs at most the total variation. -/
theorem test_bound {p : S → ℝ} {q : T → ℝ} (hp : Source p 0) (hq : Source q 0)
    (L : S → T) (u : T → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ 1) :
    ∑ s, p s * u (L s) ≤ (∑ t, q t * u t) + tv (marginalLaw p L) q := by
  let a := marginalLaw p L
  have h : ∑ t, 2 * (a t * u t - q t * u t) ≤
      ∑ t, (|a t - q t| + (a t - q t)) := by
    apply sum_le_sum
    intro t _
    obtain ⟨h0,h1⟩ := hu t
    rcases le_total (q t) (a t) with ht | ht
    · rw [abs_of_nonneg (sub_nonneg.mpr ht)]
      linarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h1)]
    · rw [abs_of_nonpos (sub_nonpos.mpr ht)]
      linarith only [mul_nonneg (sub_nonneg.mpr ht) h0]
  have hmass : ∑ t, a t = 1 := label_mass hp L
  rw [← mul_sum, sum_sub_distrib, sum_add_distrib, sum_sub_distrib, hmass, hq.2.1] at h
  rw [← test_label]
  unfold tv
  dsimp [a] at h
  linarith only [h]

theorem score_bound {p : S → ℝ} {q : T → ℝ} (L : S → T) (u : T → ℝ)
    (hu : ∀ t, |u t| ≤ 1) :
    |(∑ s, p s * u (L s)) - ∑ t, q t * u t| ≤ 2 * tv (marginalLaw p L) q := by
  rw [← test_label, ← sum_sub_distrib, tv, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro t _
  rw [← sub_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hu t)

end Laws

/-- Only the transcript is being compared. The law may depend on the
    protocol, but is common to all messages. -/
@[expose] def Private (μ : Word m → WordPair n → ℝ) (ℓ : ℕ) (ε : ℝ) : Prop :=
  ∀ L : WordPair n → WordPair ℓ, Protocol ℓ ℓ L →
    ∃ q : WordPair ℓ → ℝ, Source q 0 ∧
      ∀ z, tv (marginalLaw (μ z) L) q ≤ ε

variable {μ : Word m → WordPair n → ℝ} {ε : ℝ}

/-- A signed score of a transcript differs by at most four times the
    allowed distance between any two messages. -/
theorem Private.score (h : Private μ ℓ ε) (z z' : Word m)
    (L : WordPair n → WordPair ℓ) (hL : Protocol ℓ ℓ L)
    (u : WordPair ℓ → ℝ) (hu : ∀ t, |u t| ≤ 1) :
    ∑ s, (μ z s - μ z' s) * u (L s) ≤ 4 * ε := by
  obtain ⟨q, _, hq⟩ := h L hL
  have ha := (score_bound (p := μ z) (q := q) L u hu).trans
    (mul_le_mul_of_nonneg_left (hq z) (by norm_num))
  have hb := (score_bound (p := μ z') (q := q) L u hu).trans
    (mul_le_mul_of_nonneg_left (hq z') (by norm_num))
  simp only [sub_mul, sum_sub_distrib]
  linarith only [(le_abs_self _).trans ha, (neg_le_abs _).trans hb]

/-- One return bit suffices to test the left word and the entire
    label from the right. -/
theorem Private.test (h : Private μ ℓ ε) (hl : 1 ≤ ℓ) (z z' : Word m)
    (g : Word n → Word ℓ) (P : Word n → Word ℓ → Prop) :
    ∑ s : WordPair n, (μ z s - μ z' s) * sign (P s.1 (g s.2)) ≤ 4 * ε := by
  let f : Word ℓ → Word n → Word ℓ :=
    fun i x _ => if P x i then 1 else 0
  let u : WordPair ℓ → ℝ := fun t => sign (t.1 ⟨0, hl⟩ = 1)
  have hu : ∀ t, |u t| ≤ 1 := by
    intro t
    simp only [u, sign]
    split <;> norm_num
  have he (s : WordPair n) : u (f (g s.2) s.1, g s.2) = sign (P s.1 (g s.2)) := by
    dsimp [u, f]
    by_cases hs : P s.1 (g s.2) <;> simp [hs]
  simpa only [he] using h.score z z' _ (.respond g f) u hu

end PolylogExtractors.SplitState

end
