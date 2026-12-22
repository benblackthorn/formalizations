module

public import PEExerciseStay
public import PESampleList
import PEProofs
import PEQuestionHalf
import PESharpChanges

public section
noncomputable section

/-! # Admissible field degrees and the two choices of tag -/

section

namespace PolylogExtractors.Exercise.Tags
open Finset Classical

theorem widths (e₀ N : ℕ) :
    ∃ e : TagSizes e₀, 2 ≤ e.val ∧ 2*3^36*(N+1) ≤ e.val := by
  let k := e₀ + 2*3^36*(N+1) + 2
  have h : k < 3^k := (Nat.lt_two_pow_self).trans_le
    (Nat.pow_le_pow_left (by decide : 2 ≤ 3) k)
  have e : Even (4*3^k) := ⟨2*3^k,by omega⟩
  have a : e₀ ≤ k := by unfold k; omega
  have b : 2*3^36*(N+1) ≤ k := by unfold k; omega
  have d : 2 ≤ k := by unfold k; omega
  have p (i : ℕ) : 3*(4*3^i)/2 = 2*3^(i+1) := by rw [pow_succ]; omega
  exact ⟨⟨4*3^k,by omega,e,k+1,p k⟩,show 2 ≤ 4*3^k by omega,
    show 2*3^36*(N+1) ≤ 4*3^k by omega⟩

variable {e f : ℕ}

/-- Label the two positions by distinct all-ones and all-zeros words of length `⌊e/2⌋`. -/
@[expose] def tags (he : 2 ≤ e) : Fin 2 ↪ Word (e/2) where
  toFun j := if j = 0 then 1 else 0
  inj' := by
    have ne : (1 : Word (e/2)) ≠ 0 := fun a => one_ne_zero (congrFun a ⟨0,by omega⟩)
    intro i j b
    dsimp only at b
    split at b <;> split at b <;> first | omega | exact (ne b).elim | exact (ne b.symm).elim

/-- Linear projection onto the first bit of a nonempty field word. -/
@[expose] def bit (hf : 0 < f) : Word f →ₗ[ZMod 2] ZMod 2 := LinearMap.proj ⟨0,hf⟩

theorem seen (hf : 0 < f) : bit hf ≠ 0 := fun e => one_ne_zero
  (show (1:ZMod 2) = 0 from DFunLike.congr_fun e 1)

/-- Use phase one if the first address is zero and phase `i` otherwise. -/
@[expose] def spin {l : ℕ} (x : TagInput e f l 2) : ℂ :=
  if (x 0).1 = 0 then 1 else Complex.I

theorem bounded {l : ℕ} (x : TagInput e f l 2) : ‖spin x‖ ≤ 1 := by
  unfold spin
  split <;> simp

end PolylogExtractors.Exercise.Tags

end

/-! ## The repeated and the two-distinct-tag statistics on one law -/

section

namespace PolylogExtractors.Exercise.Tags
open Finset Classical

variable {e f : ℕ}

/-- Absolute masked correlation of tagged products’ first-bit signs under `copies × copies`, with
both `spin` weights. -/
@[expose] def score (hf : 0 < f) (l : ℕ) (mul : Word f → Word f → Word f)
    (c : Word (e/2) → Word e → Word f) (i : Fin 2 → Word (e/2))
    (M : (Fin 2 → Word e) → (Fin 2 → Word e) → ℂ) :=
  ‖∑ x, ∑ y, (copies e f l x : ℂ) * (copies e f l y : ℂ) * spin x * spin y *
      M (fun j => (x j).1) (fun j => (y j).1) *
      ∏ j, if bit hf (taggedProduct mul c (i j) (x j + y j)) = 0 then (1:ℂ) else -1‖

/-- Bound `score` for unmasked labels `(1,0)` and masked labels `(0,0)`, with both mask values
attained on support. -/
@[expose] def Tested (he : 2 ≤ e) (hf : 0 < f) (l : ℕ)
    (mul : Word f → Word f → Word f) (c : Word (e/2) → Word e → Word f) : Prop :=
  let bound := (2:ℝ)^(-(tagSlack * e / 2))
  score hf l mul c (tags he) (fun _ _ => 1) ≤ bound ∧
  score hf l mul c (fun _ => 0) mask ≤ bound ∧
  ∃ x y : TagInput e f l 2, 0 < copies e f l x ∧ 0 < copies e f l y ∧
    mask (fun j => (x j).1) (fun j => (x j).1) = 0 ∧
    mask (fun j => (x j).1) (fun j => (y j).1) = 1

theorem tests (he : 2 ≤ e) (hf : 0 < f) (l : ℕ)
    {mul : Word f → Word f → Word f} {c : Word (e/2) → Word e → Word f}
    (h : TagCorrelation l mul c ∧ MaskTagCorrelation l mul c) :
    Tested he hf l mul c := by
  have b : 2*1 ≤ 2^(e/2) :=
    show 2^1 ≤ 2^(e/2) from Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨?_,?_,two_outcomes (by omega) _ _⟩
  · simpa only [score,mul_one,Nat.cast_one] using h.1 2 1 le_rfl rfl b (tags he) first
      (fun _ => bit hf) _ _ spin spin (fun _ => seen _) (caps e f l) (caps e f l) bounded bounded
  · simpa only [score,mul_one,Nat.cast_one] using h.2 2 1 le_rfl rfl b (fun _ => 0) first
      (fun _ => bit hf) _ _ spin spin mask (fun _ => seen _) (caps e f l) (caps e f l)
      bounded bounded (fun _ _ => by unfold mask; split <;> simp) (keeps _)

end PolylogExtractors.Exercise.Tags

end

/-! ## Simultaneous admissible field degrees, data widths and masked tests -/

section

namespace PolylogExtractors.Exercise.Tags
open Finset Classical

theorem tags_applied :
    ∃ e₀ l₀ : ℕ, 1 ≤ e₀ ∧ 1 ≤ l₀ ∧
    ∃ (mul : (e : TagSizes e₀) → Word (3*e.val/2) → Word (3*e.val/2) → Word (3*e.val/2))
      (c : (e : TagSizes e₀) → Word (e.val/2) → Word e.val → Word (3*e.val/2)),
      Program (fun z : (e : TagSizes e₀) × Word (3*e.val/2) × Word (3*e.val/2) => 2^z.1.val)
        (fun z => registers [z.1.val,number z.2.1,number z.2.2])
        (fun z => number (mul z.1 z.2.1 z.2.2)) ∧
      Program (fun z : (e : TagSizes e₀) × Word (e.val/2) × Word e.val => 2^z.1.val)
        (fun z => registers [z.1.val,number z.2.1,number z.2.2])
        (fun z => number (c z.1 z.2.1 z.2.2)) ∧
      ∀ N : ℕ, ∃ e : TagSizes e₀, 2*3^36*(N+1) ≤ e.val ∧
        BinaryFieldProduct (mul e) ∧ (∀ i a, c e i a ≠ 0) ∧
        ∃ (he : 2 ≤ e.val) (hf : 0 < 3*e.val/2), Tested he hf (l₀+N) (mul e) (c e) := by
  obtain ⟨e₀,l₀,a,b,m,c,h,u,v⟩ := Verified.tags
  refine ⟨e₀,l₀,a,b,m,c,u,v,?_⟩
  intro N
  obtain ⟨e,d,r⟩ := widths e₀ N
  have hf : 0 < 3*e.val/2 := by omega
  exact ⟨e,r,(h e).1,(h e).2.1,d,hf,tests d hf _ ((h e).2.2 _ (Nat.le_add_right l₀ N))⟩

end PolylogExtractors.Exercise.Tags

end

/-! ## The limiting profile at an attained extra bit -/

section

open Classical Finset
namespace PolylogExtractors.Numeral

open ChangeCurve

/-- Four changes, one observed bit, and residue three give ratio one quarter
at the winning length. Both programs use the very same parameters. -/
theorem curve_applied :
    ∃ (D E : Mode → Case → Prop) (G F : (b : Mode) → (p : Case) → p.Map),
      Uniform D G ∧ Uniform E F ∧
    (∀ (ε : ℝ) (N : ℕ), 0 < ε → ∃ (p : Case) (m : ℕ),
      p.Valid ∧ N ≤ p.n ∧ p.n = 2*p.k ∧ p.t = 4 ∧ p.obs = 1 ∧ p.ρ = 1 ∧
      p.k = p.obs + m*5+3 ∧ p.l = m+1 ∧ p.ratio = 1/4 ∧
      ∀ b : Mode, D b p ∧ E b p ∧ limitValue 4 (1/4) - ε ≤ p.optimum b ∧
        p.protects b (G b p) (limitValue 4 (1/4)+ε) ∧ p.protects b (F b p) (1/2) ∧
        (∃ μ : Word p.n → ℝ, Sample.ExactSource μ p.k ∧
          changeError b μ μ (Sample.bit p.obs) (Sample.move p.n p.t)
            (Sample.stay p.n p.t) (F b p) ≤ 1/2) ∧
        ∀ L H, Case.protects {p with l := L} b H (1/2) → L ≤ m+1) := by
  obtain ⟨D,G,u,f⟩ := ChangeCurve.attained
  obtain ⟨E,F,v,g⟩ := ChangeCurve.half_attained
  obtain ⟨C,w⟩ := Case.half_converse (t := 4) (r := 3) (by decide) (by decide)
  obtain ⟨A,a⟩ := g 4 (by decide)
  refine ⟨D,E,G,F,u,v,?_⟩
  intro ε N h
  obtain ⟨B,b⟩ := f 4 (1/4) ε (by norm_num) h
  obtain ⟨p,m,k,n,d,e,q,t,_,r,_,s⟩ := Case.inhabited 4 3 (A+B+C) N 1 1 (by decide) (by decide)
  let y := {p with l := m+1}
  have z : y.ratio = 1/4 := by
    have i := Case.ratio_at (p := p) (m := m) (r := 3) (d := 1)
      (by rw [t];exact r)
    exact i.trans (by rw [t];norm_num)
  refine ⟨y,m,k,n,d,t,e,q,r,rfl,z,?_⟩
  intro j
  obtain ⟨i,l,o⟩ := b y j k t z (s.weaken (by omega))
  have ex : Exact E F p (m+1) j := a p m 3 k t (by decide) r (s.weaken (by omega)) j
  obtain ⟨μ,c⟩ := Sample.law (by omega : 1 ≤ p.k) k.2.1
  have good : y.protects j (F j y) (1/2) := ex.2.1
  exact ⟨i,ex.1,l,o,good,⟨μ,c,good μ μ c.1 c.1 _ (Sample.observed _ _ _) _ _⟩,
    fun L H => w {p with l := L} m k t r (s.weaken (by omega : C ≤ A+B+C)).linear j H⟩

/-- With two changes and residue one the construction attains the floor `m`.
The limit comparison applies at ratio two with tolerance 1/64. -/
theorem curve_verified :
    ∃ (D E : Mode → Case → Prop) (G F : (b : Mode) → (p : Case) → p.Map),
      Uniform D G ∧ Uniform E F ∧ ∃ (p : Case) (m : ℕ),
        p.Valid ∧ 128 ≤ p.n ∧ p.n = 2*p.k ∧ p.t = 2 ∧ p.obs = 1 ∧ p.ρ = 1 ∧
        p.k = p.obs + m*3+1 ∧ p.l = m ∧ p.ratio = 2 ∧
        (∀ b : Mode, D b p ∧ limitValue 2 2 - 1/64 ≤ p.optimum b ∧
          p.protects b (G b p) (limitValue 2 2 + 1/64) ∧ Exact E F p m b) := by
  obtain ⟨D,G,u,f⟩ := Verified.curve
  obtain ⟨B,h⟩ := f 2 2 (1/64) (by norm_num) (by norm_num)
  obtain ⟨E,F,v,w⟩ := half_examples
  obtain ⟨p,m,k,n,d,e,q,t,l,r,a,s,g⟩ := w 2 1 B 128 1 1 (by decide) (by decide)
  have z : p.ratio = 2 := a.trans (by norm_num)
  refine ⟨D,E,G,F,u,v,p,m,k,n,d,t,e,q,r,l,z,?_⟩
  intro j
  obtain ⟨i,x,y⟩ := h p j k t z s
  exact ⟨i,x,y,g j p.l⟩

/-- At residue two, the threshold 2^r = t+2 is met exactly. The winning
map exists in each mode. The converse tests every further length. -/
theorem exactHalf_verified :
    ∃ (D : Mode → Case → Prop) (G : (b : Mode) → (p : Case) → p.Map),
      Uniform D G ∧ ∃ (p : Case) (m : ℕ),
        p.Valid ∧ 128 ≤ p.n ∧ p.n = 2*p.k ∧ p.t = 2 ∧ p.obs = 1 ∧ p.ρ = 1 ∧
        p.k = p.obs + m*3+2 ∧ p.l = m+1 ∧ p.ratio = 1/2 ∧
        (∀ b : Mode, D b p ∧ p.protects b (G b p) (1/2) ∧
          ∀ L H, Case.protects {p with l := L} b H (1/2) → L ≤ m+1) := by
  obtain ⟨C,c⟩ := Verified.exactHalf (t:=2) (r:=2) (by decide) le_rfl
  obtain ⟨D,G,u,w⟩ := half_examples
  obtain ⟨p,m,k,n,d,e,q,t,_,r,_,s,g⟩ := w 2 2 C 128 1 1 (by decide) le_rfl
  let y := {p with l := m+1}
  have z : y.ratio = 1/2 := by
    have i := Case.ratio_at (p:=p) (m:=m) (r:=2) (d:=1) (by rw [t]; exact r)
    exact i.trans (by rw [t]; norm_num)
  refine ⟨D,G,u,y,m,k,n,d,t,e,q,r,rfl,z,?_⟩
  intro j
  have ex : Exact D G p (m+1) j := g j p.l
  exact ⟨ex.1,ex.2.1,fun L H => c {p with l := L} m k t r s.linear j H⟩

end PolylogExtractors.Numeral

end

/-! ## Recovery when the disclosed threshold changes -/

section

open Classical Finset
namespace PolylogExtractors.Numeral

open Recovery

/-- Two full-entropy eight-bit inputs with one observed bit. -/
@[expose] def evenInput : Context := ⟨8,8,8,1,1⟩
/-- Eight-bit inputs with respective entropy thresholds eight and five and one observed bit. -/
@[expose] def tiltedInput : Context := ⟨8,8,5,1,1⟩

/-- A fully revealing output meets half error on independent copies of an eight-bit source. -/
@[expose] def Copies (m : Mode) :=
  ∃ F : Word 8 × Word 8 → Word (capacity 8 m),
    Reveals m (fun x y => F (read m x y)) ∧
    ∃ μ : Word 8 → ℝ, Sample.ExactSource μ 8 ∧
      Recovery.loss evenInput m μ μ (Sample.bit 1) (fun x y => F (read m x y)) ≤ 1/2

private theorem copies (h : Criterion) (m : Mode) : Copies m := by
  have v : Recovery.Range evenInput := by unfold Recovery.Range; decide
  have a : capacity 8 m = evenInput.available m + 1 - evenInput.u := by cases m <;> decide
  let i : Recovery.Feasible m := ⟨evenInput,v,a.le⟩
  obtain ⟨F,w,_⟩ := (h m).1
  have y : ∃ G : Word 8 × Word 8 → Word (capacity 8 m),
      Reveals m (fun x y => G (read m x y)) := by
    rw [a]
    exact ⟨F i,w i⟩
  obtain ⟨G,s⟩ := y
  have x : capacity 8 m + evenInput.u = evenInput.available m + 1 := by cases m <;> decide
  have e : recover evenInput m (fun x y => G (read m x y)) := by
    rw [recover,ite_eq_right (show ¬ (m = .sum ∧ evenInput.k₁ ≠ evenInput.k₂) by
      exact fun d => d.2 rfl)]
    exact s
  have b := ((h m).2 evenInput _ _ v (by rw [x];omega)).1 ⟨x,e⟩
  obtain ⟨μ,d⟩ := Sample.law (k := 8) (by decide) le_rfl
  exact ⟨G,s,μ,d,b.2 μ μ d.1 d.1 (Sample.bit 1)⟩

/-- A competitor with separate access to the inputs can return the first
summand. This passes the one-direction comparison and fails the other. -/
theorem half_applied :
    Copies .pair ∧ Copies .sum ∧
    (∃ μ ν, Sample.ExactSource μ 8 ∧ Sample.ExactSource ν 5 ∧
      Recovery.loss tiltedInput .sum μ ν (Sample.bit 1) (fun x _ => x) ≤ 1/2) ∧
    ∃ μ ν A, Source μ 8 ∧ Source ν 8 ∧ Separate A ∧ Observed A 0 ∧
      1/2 < Recovery.loss evenInput .sum μ ν A (fun x _ => x) := by
  have v : Recovery.Range tiltedInput := by unfold Recovery.Range;decide
  have w : Recovery.Range evenInput := by unfold Recovery.Range;decide
  have g := (Verified.half .sum).2 tiltedInput 8 (fun x _ => x) v (by decide)
  have f := (Recovery.criterion .sum).2 evenInput 8 (fun x _ => x) w (by decide)
  obtain ⟨μ,c⟩ := Sample.law (k := 8) (by decide) le_rfl
  obtain ⟨ν,d⟩ := Sample.law (n := 8) (k := 5) (by decide) (by decide)
  refine ⟨copies Recovery.criterion .pair,copies Recovery.criterion .sum,
    ⟨μ,ν,c,d,(g.1 ⟨rfl,?_⟩).2 μ ν c.1 d.1 _⟩,f.2 ?_⟩
  · simp [recover,tiltedInput]
    exact Function.injective_id
  intro u
  have i : Reveals .sum (fun (x _ : Word 8) => x) := by
    simpa [recover,evenInput] using u.2
  have e : (0 : Word 8) = 1 := i.1 0 rfl
  simpa using congrFun e 0

end PolylogExtractors.Numeral

end

/-! ## Reserving four reports at the quarter-error threshold -/

section

open Classical Finset
namespace PolylogExtractors.Numeral

/-- Seventeen output bits, four changes and a one-bit observation give
mean two when the source entropy is 87. The reserved-list size condition
then holds with equality. -/
@[expose] def strip (w : Word 100 × Word 100) := window 17 0 (w.1+w.2)

theorem alphabet (m : Mode) : letters m strip = 2^17 := by
  have a : Labels.column m strip 0 = Set.univ := by
    cases m <;> simp [Labels.column,strip,read,Set.range_eq_univ.mpr
      (Window.onto (by decide : 17 ≤ 100))]
  have b := Labels.upper m strip 0
  rw [a,Nat.card_eq_fintype_card,Fintype.card_setUniv] at b
  exact (le_antisymm (Labels.size m strip).2 b).trans (TV.card _)

private theorem large (m : Mode) : 2 ≤ letters m strip := by rw [alphabet];decide

private theorem root : Real.sqrt 262144 = 512 :=
  (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)

/-- Four substitutions yield two distinct error lower bounds above one quarter for the 17-bit
prefix. -/
@[expose] def TwoBounds (m : Mode) :=
  ∃ a b : ℝ, 1/4 < b ∧ b < a ∧
    labelAttack m strip 87 4 1 a ∧ labelAttack m strip 87 4 1 b

theorem labels_applied : TwoBounds .pair ∧ TwoBounds .sum ∧ 101/400 < excess 1 2 := by
  have u := Verified.labels .pair 100 87 4 17 1 (by decide) (by decide) (by decide) strip
  have v := Proofs.labels .sum 100 87 4 17 1 (by decide) (by decide) (by decide) strip
  have a := Proofs.reserved .pair 100 87 4 17 1 2 (by decide) (by decide) (by decide)
    (by decide) strip (large .pair) (by norm_num [alphabet])
  have b := Verified.reserved .sum 100 87 4 17 1 2 (by decide) (by decide) (by decide)
    (by decide) strip (large .sum) (by norm_num [alphabet])
  have e := Verified.margin 2 (by decide) 1 2 (by norm_num) le_rfl (by norm_num) (by norm_num)
  refine ⟨⟨_,_,?_,?_,u,a⟩,⟨_,_,?_,?_,v,b⟩,?_⟩ <;>
    norm_num [alphabet,root] at e ⊢ <;> linarith only [e]

end PolylogExtractors.Numeral

end

/-! ## A full signed experiment at the critical integer length -/

section

open Classical Finset
namespace PolylogExtractors.Numeral

open Expanded

/-- A four-change experiment with a joint observation, one always-altered sum and one unchanged
sum. -/
@[expose] def Genuine (q : Expanded.Experiment) :=
  q.Full ∧ q.extra = false ∧ q.p.exactLength ∧ q.p.t = 4 ∧ q.p.b = 2 ∧
  q.A 0 0 ≠ q.A 1 0 ∧ q.A 0 0 ≠ q.A 0 1 ∧
  ∃ i j, ∀ x y, q.rival i x y ≠ q.main x y ∧ q.rival j x y = q.main x y

theorem genuine : ∃ q : Expanded.Experiment, Genuine q := by
  obtain ⟨A,_,s⟩ := Headline.seed
  obtain ⟨kit⟩ := JointCells.kit_of s staggered_reads
  obtain ⟨C,c,_,_,u⟩ := JointChanges.adequate (A := A) kit.J kit.C
  obtain ⟨j,_,a⟩ := Sample.large (Sample.surcharge C) 1
  let p : JointChanges.Plan := ⟨Sample.listCase j (Sample.K j+3) 2 4,.sum,c⟩
  have d : p.k ≤ p.n := by change Sample.K j+3 ≤ Sample.N j;unfold Sample.N Sample.K;omega
  have e : JointChanges.Fits kit p := u _ _
    (Sample.list_paid a (Nat.le_add_right _ _) d (by decide) le_rfl (by decide) (by decide))
  have i := e.sound (a := false) (by simp)
  obtain ⟨X⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Word p.k) ≤ Fintype.card (Word p.n) by
      rw [TV.card,TV.card]; exact Nat.pow_le_pow_right (by decide) d)
  have o := Sample.observed p.k p.obs p.ρ
  have k : p.need.k ≤ p.k := by change p.m/4 ≤ p.k;have := i.setup.valid_m;omega
  have z : 0 < p.k := by change 0 < Sample.K j + 3; omega
  obtain ⟨l,r⟩ := Sample.varies z (by change 0 < 1;decide : 0 < p.obs)
  let q := trial (e.make false) X X (Sample.bit p.obs) (Sample.move p.n p.t) (Sample.stay p.n p.t)
  have v : q.Full := ⟨⟨i.setup,i.extra,X.injective,X.injective,i.hash⟩,o,i.seed,k⟩
  have x : p.exactLength := by
    change (4+1)*(((Sample.K j+3-1)+2-2*2)/(4+1))+2*2 = Sample.K j+3-1+2
    unfold Sample.K
    omega
  refine ⟨q,v,rfl,x,rfl,rfl,l,r,⟨0,by change 0 < 4;decide⟩,⟨1,by change 1 < 4;decide⟩,?_⟩
  intro x y
  refine ⟨?_,rfl⟩
  change X x + 1 + X y ≠ X x + X y
  exact fun w => Sample.moved (z.trans_le d) (X x) (add_right_cancel w)

end PolylogExtractors.Numeral

end

/-! ## Strict slack from the retained integer counts -/

section

open Classical Finset
namespace PolylogExtractors.Numeral

open JointChanges.Plan
open Expanded.Experiment

/-- The coefficient and retained counts come from the four-change experiment. -/
theorem last_applied :
    ∃ q : Expanded.Experiment, Genuine q ∧
      (∃ Z : q.Trial → ℤ, ∀ z, (Z z : ℝ) = q.observed z) ∧
      avg (fun z : q.Trial => |Real.sqrt (q.lam*q.v z.1)*q.U z/q.lam +
        q.bias z.2.1 * q.v z.1|) < 1/2 := by
  obtain ⟨q,y⟩ := genuine
  choose Z hz using q.observed_integral
  have h := y.1.good
  have e := y.2.1
  have r : avg (fun z : q.Trial => |Real.sqrt (q.lam*q.v z.1)*q.U z/q.lam +
      q.bias z.2.1 * q.v z.1|) + 200*q.p.δ ≤ 2*q.p.eps := by
    obtain ⟨t,w,f,s,u⟩ := h.last_inputs e y.2.2.1 Z hz
    simp only [bias,t]
    exact Verified.last (Y := q.Row) (S := q.Ω) (C := Word (q.l-q.p.d))
      q.p.B q.p.b h.scale.accuracy (by have := q.p.basic; omega)
      q.lam q.v (fun s => mark s.val) q.U Z w.1 w.2 q.v_nn q.normalized
      (fun s => mark_unit s.val) (h.balanced e) f s u
  change _ ≤ 2*(1/2^q.p.b) at r
  refine ⟨q,y,⟨Z,hz⟩,?_⟩
  rw [y.2.2.2.2.1] at r
  linarith only [r,q.p.precision]

end PolylogExtractors.Numeral

end
