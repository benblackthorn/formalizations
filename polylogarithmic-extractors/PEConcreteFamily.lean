module

public import PETalk
import PECodecLabels

public section
noncomputable section

open PolylogExtractors.Mosaic renaming test_map → test_label

/-! # An infinite family admitting every fixed entropy coefficient -/

section

open Classical Finset
namespace PolylogExtractors.Sample

/-- The entropy is exactly half the dimension. The additive five fixes the
desired residue when one bit is disclosed before the list of changes. -/
@[expose] def K (j : ℕ) := 5*j+5
/-- Input dimension twice the entropy in the half-rate examples. -/
@[expose] def N (j : ℕ) := 2*K j
/-- Logarithmic scale at the sample dimension `N j`. -/
@[expose] def L (j : ℕ) := scale (N j)
/-- The sample entropy covers `C` times the tenth power of the logarithmic scale. -/
@[expose] def ample (C j : ℕ) := C*L j^10 ≤ K j

variable {j c d : ℕ}
theorem small_le (j : ℕ) : K j ≤ N j := by unfold N; omega
theorem scale_pos (j : ℕ) : 20 ≤ L j := Nat.le_add_right _ _
theorem ample.lower (u : ample c j) (v : d ≤ c) : ample d j :=
  (Nat.mul_le_mul_right _ v).trans u

private theorem large_power {v : ℕ} (h : 10 ≤ v) : 11*v+10 ≤ 2^v := by
  induction v,h using Nat.le_induction with
  | base => decide
  | succ v _ ih => rw [pow_succ]; omega

theorem large (C M : ℕ) : ∃ j : ℕ, M ≤ j ∧ ample C j := by
  let v := 32+C+M
  let j := 2^(2^v)
  have i : 32+C+M ≤ v := le_rfl
  have y : v ≤ 2^v := Nat.lt_two_pow_self.le
  have z : v ≤ j := y.trans Nat.lt_two_pow_self.le
  have d : 2*N j ≤ 2^(2^v+6) := by
    rw [pow_add]
    unfold N K j at *
    omega
  have e : L j ≤ 2^(v+1) := by
    have w := Nat.clog_le_of_le_pow d
    rw [pow_succ,L,scale]
    omega
  refine ⟨j,by omega,?_⟩
  have c : C ≤ 2^v := by omega
  calc
    C*L j^10 ≤ 2^v*(2^(v+1))^10 := Nat.mul_le_mul c (Nat.pow_le_pow_left e _)
    _ = 2^(v+(v+1)*10) := by rw [pow_add _ v ((v+1)*10),pow_mul]
    _ ≤ j := Nat.pow_le_pow_right (by decide) (by have := large_power (by omega : 10 ≤ v); omega)
    _ ≤ K j := by unfold K; omega

end PolylogExtractors.Sample

end

/-! ## Simultaneous input conditions for the three coding programs -/

section

open Classical Finset
namespace PolylogExtractors.Concrete

open SplitState Sample

/-- The numerical premises of both privacy converses and the random batch
existence theorem. The communication budget is positive on both sides. -/
@[expose] def Inputs (p : Params) (t R : ℕ) :=
  2 ≤ p.m ∧ 2 ≤ p.ℓ ∧ 2 ≤ p.b ∧ 2 ≤ t ∧ p.ℓ ≤ p.n ∧
    (t+1)*p.m+2*p.ℓ+2*p.b+R ≤ 2*p.n ∧
    p.m+p.ℓ+2*p.b+Nat.clog 2 (2*p.n)+R ≤ p.n

theorem admissible (A C B R M : ℕ) {m ℓ b t : ℕ} (hm : 2 ≤ m) (hl : 2 ≤ ℓ)
    (hb : 2 ≤ b) (ht : 2 ≤ t) :
    ∃ n : ℕ, M ≤ n ∧
      let p : Params := ⟨n,m,ℓ,b⟩
      Inputs p t R ∧ Room A C p ∧ ∀ f : Bool, ManyRoom A B f p t := by
  let Q := (C+B*t+1)*(b+1)
  obtain ⟨j,h,u⟩ := large Q (M + ((t+1)*m+2*ℓ+2*b+R))
  have z := scale_pos j
  have sl : 1 ≤ L j := by omega
  have sq : 1 ≤ Q := by change 0 < Q; unfold Q; positivity
  have x : L j ≤ K j := (Nat.le_self_pow (by decide : 10 ≠ 0) _).trans
    ((Nat.le_mul_of_pos_left _ sq).trans u)
  have pay {c : ℕ} (d : c ≤ C+B*t+1) : c*(b+L j)*L j^4 ≤ K j := by
    have e : b+L j ≤ (b+1)*L j := by
      rw [add_mul,one_mul]; exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ sl) _
    calc
      _ ≤ (C+B*t+1)*((b+1)*L j)*L j^4 := by gcongr
      _ = Q*L j^5 := by unfold Q;ring
      _ ≤ _ := (Nat.mul_le_mul_left Q (Nat.pow_le_pow_right sl (by decide : 5 ≤ 10))).trans u
  have k : M + ((t+1)*m+2*ℓ+2*b+R) ≤ K j := h.trans (by unfold K;omega)
  have lm : m ≤ (t+1)*m := Nat.le_mul_of_pos_left _ (by omega)
  have d : K j ≤ N j - (m+ℓ) := by unfold N;omega
  have l : Nat.clog 2 (2*N j) ≤ K j := by unfold L scale at x;omega
  refine ⟨N j,by unfold N;omega,?_,?_,?_⟩
  · simp only [Inputs,N] at *; omega
  · dsimp only [Room]
    have w : 1 ≤ K j := by omega
    exact ⟨by omega,by omega,by unfold N;omega,w.trans d,
      Or.inl (by rw [zero_add,← pow_mul]; exact (pay (show C ≤ C+B*t+1 by omega)).trans d)⟩
  intro f
  dsimp only [ManyRoom]
  let r := if f then t-1 else t/2
  have v : (r+1)*m ≤ (t+1)*m := Nat.mul_le_mul_right _ (by unfold r;split <;> omega)
  have g : K j ≤ N j - (ℓ+(r+1)*m) := by unfold N;omega
  exact ⟨by omega,by omega,by omega,lt_of_lt_of_le (by omega : 0 < K j) g,
    Or.inl ((pay (show B*t ≤ C+B*t+1 by omega)).trans g)⟩

end PolylogExtractors.Concrete

end

/-! ## A nonconstant joint level test and exact-entropy source laws -/

section

open Classical Finset
namespace PolylogExtractors.Sample

variable {n k u ρ : ℕ}

/-- The first coordinate exists and equals one. -/
@[expose] def flag (x : Word n) : Prop :=
  ∃ i : Fin n, i.val = 0 ∧ x i = 1

/-- Repeat the exclusive-or of the two initial flags across `u` coordinates. -/
@[expose] def bit (u : ℕ) (x y : Word n) : Word u :=
  if flag x ↔ flag y then 0 else 1

theorem varies (a : 0 < n) (b : 0 < u) :
    bit u (0 : Word n) 0 ≠ bit u (1 : Word n) 0 ∧ bit u (0 : Word n) 0 ≠ bit u (0 : Word n) 1 := by
  have i : flag (1 : Word n) := ⟨⟨0,a⟩,rfl,rfl⟩
  have j : ¬flag (0 : Word n) := by simp [flag]
  have f : (0 : Word u) ≠ 1 := by
    intro e
    simpa using congrFun e ⟨0,b⟩
  simp [bit,i,j,f]

private theorem separate (w : Word u) :
    ∃ A B : Word n → ℝ, ∀ x y, sign (bit u x y = w) = A x * B y := by
  let a := sign (0 = w)
  let b := sign (1 = w)
  refine ⟨fun x => if flag x then a else b,fun y => if flag y then 1 else a*b,?_⟩
  intro x y
  by_cases l : flag x <;> by_cases r : flag y <;> by_cases z : 0 = w <;>
    by_cases e : 1 = w <;> simp [bit,l,r,a,b,sign,z,e]

theorem observed (n u ρ : ℕ) : Observed (bit (n := n) u) ρ := by
  intro i
  obtain ⟨A,B,v⟩ := separate (n := n) i
  refine ⟨fun x y => by by_cases h : bit u x y = i <;> simp [sign,h], Unit,inferInstance,fun _ => 1,
    fun _ => Matrix.vecMulVec (fun x => (A x:ℂ)) (fun y => (B y:ℂ)),
    fun _ => zero_le_one,by simp,fun _ => ?_,?_⟩
  · exact (Matrix.rank_vecMulVec_le _ _).trans (Nat.one_le_pow _ _ (by decide))
  intro x y
  simp [Matrix.vecMulVec,v]

end PolylogExtractors.Sample

end

/-! ## Testing the observation on words of positive probability -/

section

open Classical Finset
namespace PolylogExtractors.Sample

variable {n k : ℕ}

/-- The uniform law on a set of size `2^k` containing the all-zero and all-one words.
When `n > 0` these words differ in their first bit. -/
@[expose] def ExactSource (μ : Word n → ℝ) (k : ℕ) : Prop :=
  Source μ k ∧ ∃ S : Finset (Word n), S.card = 2^k ∧ μ = flat S ∧ 0 ∈ S ∧ 1 ∈ S

theorem law (a : 1 ≤ k) (h : k ≤ n) : ∃ μ : Word n → ℝ, ExactSource μ k := by
  have r : ({0,1} : Finset (Word n)).card ≤ 2^k := by
    have t : 2 ≤ 2^k := Nat.le_self_pow (by omega) _
    exact (card_insert_le _ _).trans (by simpa)
  have b : 2^k ≤ (univ : Finset (Word n)).card := by
    simp only [card_univ,Word,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    exact Nat.pow_le_pow_right (by decide) h
  obtain ⟨S,e,_,d⟩ := exists_subsuperset_card_eq (subset_univ _) r b
  exact ⟨flat S,from_flat d.ge,S,d,rfl,e (by simp),e (by simp)⟩

end PolylogExtractors.Sample

end

/-! ## Both moved and marked arguments on the same list -/

section

open Classical Finset
namespace PolylogExtractors.Sample

variable {n t u l : ℕ}

/-- Complement every bit on the first substitution and leave subsequent inputs unchanged. -/
@[expose] def move (n t : ℕ) : Changes n t := fun i x => if i.val = 0 then x+1 else x
/-- Keep the right input unchanged for every substitution. -/
@[expose] def stay (n t : ℕ) : Changes n t := fun _ y => y

theorem moved (p : 0 < n) (x : Word n) : x+1 ≠ x := by
  intro f
  have g : (1 : Word n) = 0 := add_left_cancel (f.trans (add_zero _).symm)
  simpa using congrFun g ⟨0,p⟩

theorem active (p : 0 < n) (x y : Word n) :
    distinct (move n 1) (stay n 1) x y := by
  intro i
  rw [changed,move,stay,ite_eq_left (show i.val = 0 by omega)]
  exact fun h => moved p x (add_right_cancel h)

theorem marked (p : 0 < n) (m : Mode) (F : Word n × Word n → Word l)
    (x y : Word n) (i : Fin t) :
    reports m (move n t) (stay n t) F x y i =
      if i.val = 0 then some (F (read m (x+1) y)) else none := by
  have a : read m (x+1) y ≠ read m x y := by
    intro h
    cases m
    · exact moved p x (congrArg Prod.fst h)
    exact moved p x (add_right_cancel (congrArg Prod.fst h))
  by_cases h : i.val = 0 <;> simp [reports,move,stay,h,a]

/-- Sign equal to one exactly when the two initial flags agree. -/
@[expose] def crossing (x y : Word n) := sign (bit 1 x y = 0)
/-- Sign of the first-coordinate flag used as a separate weight. -/
@[expose] def side (x : Word n) := sign (flag x)

theorem product (n ρ : ℕ) {P T : ℕ} (p : 5 ≤ P) (t : 1 ≤ T) :
    ProductTest (crossing (n := n)) ρ P T := by
  refine ⟨1,t,fun _ => crossing,fun _ => ⟨5,by decide,p,observed n 1 ρ 0⟩,?_⟩
  intro x y
  simp

theorem weight (n : ℕ) : Weight (side (n := n)) := by
  intro x
  by_cases h : flag x <;> simp [side,sign,h]

end PolylogExtractors.Sample

end

/-! ## A two-way exchange and requests with and without feedback -/

section

open Classical Finset
namespace PolylogExtractors.Concrete

open SplitState
variable {n m ℓ : ℕ}

/-- Transcript repeating each state’s first flag in its own message of length `ℓ`. -/
@[expose] def exchange (ℓ : ℕ) (s : WordPair n) : WordPair ℓ :=
  (Sample.bit ℓ s.1 0,Sample.bit ℓ 0 s.2)

theorem protocol : Protocol (n := n) ℓ ℓ (exchange ℓ) :=
  Protocol.respond (Sample.bit ℓ 0) (fun _ x => Sample.bit ℓ x 0)

theorem speaks (a : 0 < n) (b : 0 < ℓ) :
    exchange ℓ ((0,0) : WordPair n) ≠ exchange ℓ ((1,0) : WordPair n) ∧
    exchange ℓ ((0,0) : WordPair n) ≠ exchange ℓ ((0,1) : WordPair n) := by
  obtain ⟨x,y⟩ := Sample.varies a b
  exact ⟨fun e => x (congrArg Prod.fst e),fun e => y (congrArg Prod.snd e)⟩

/-- First move the left state. With feedback, move the right state after
a rejection. In all other later rounds, leave both states unchanged. -/
@[expose] def ask (feedback : Bool) : Request n m ℓ := fun _ i =>
  match i with
  | 0 => fun _ => (fun x => x+1,id)
  | _+1 => fun h =>
    if feedback = true ∧ h 0 = some none then (id,fun y => y+1) else (id,id)

theorem permitted (f : Bool) : Permitted f (ask (n := n) (m := m) (ℓ := ℓ) f) := by
  cases f
  · right
    intro w t h g
    cases t <;> simp [ask]
  left; rfl

/-- With a silent protocol, one decoder rejects (1,0) and accepts (1,1).
The two resulting histories give different second requests. -/
private theorem second_request (a : 0 < n) :
    ∃ (D : Decoder n m) (w : WordPair ℓ), Protocol (n := n) ℓ ℓ (fun _ => w) ∧
      let F : Request n m ℓ := ask true
      F w 1 (history D F w (0,0) 1) ≠ F w 1 (history D F w (0,1) 1) := by
  refine ⟨fun s => if s.2 = 0 then none else some 0,(0,0),Protocol.stop,?_⟩
  intro F h
  have j : (1 : Word n) ≠ 0 := by simpa using Sample.moved a 0
  simpa [F,ask,history,report,j] using congrFun (congrArg Prod.snd h) 0

theorem depends (a : 0 < n) : ¬ Permitted false (ask (n := n) (m := m) (ℓ := ℓ) true) := by
  rintro (e|u)
  · contradiction
  obtain ⟨_,w,_,h⟩ := second_request (m := m) (ℓ := ℓ) a
  exact h (u w 1 _ _)

end PolylogExtractors.Concrete

end

/-! ## Passing from exact sampling and the full report to transcript privacy -/

section

open Classical Finset
namespace PolylogExtractors.Concrete

open SplitState
variable {p : Params} {a n m : ℕ}

/-- Distribution of the two encoded states for message `z` and uniform random tape. -/
@[expose] def encoded (E : Encoder n m a) (z : Word m) :=
  marginalLaw (fair a) (E z)

/-- Each message induces a probability law supported on states decoding to that message. -/
@[expose] def CorrectLaw (E : Encoder n m a) (D : Decoder n m) :=
  (∀ z, Source (encoded E z) 0) ∧ (∀ z s, 0 < encoded E z s → D s = some z)

private theorem tape_eq (a : ℕ) : dice (Word a) = fair a := by
  funext x
  simp only [dice,AdviceLift.even,TV.card_real,fair]

theorem correct {E : Encoder n m a} {D : Decoder n m}
    (h : ∀ z s, marginalLaw (fair a) (E z) s =
      if D s = some z then 1/(Nat.card {x : WordPair n // D x = some z} : ℝ) else 0) :
    CorrectLaw E D := by
  constructor
  · intro z
    simpa only [encoded,law,tape_eq] using Mean.law_source (E z)
  intro z s v
  by_contra e
  simp [encoded,h,e] at v

theorem privacy {E : Encoder p.n p.m a} {D : Decoder p.n p.m} (h : Works p E D) :
    Private (encoded E) p.ℓ (1/(2:ℝ)^p.b) := by
  intro L g
  have r := Limit.independent_source p.n
  have push {Y : Type} [Fintype Y] (V : WordPair p.n → Y) :
      Source (marginalLaw (independent p.n) V) 0 :=
    History.source_zero (Net.marg_pos r.1 V) (label_mass r V)
  refine ⟨_,push L,?_⟩
  intro z
  let V := view D L (fun _ => id) (fun _ => id)
  have tape : Source (fair a) 0 := by
    simpa only [tape_eq] using Mean.dice_source (Word a)
  refine Code.tv_le (label_mass ((correct h.2.1).1 z) L) (label_mass r L) ?_
  intro u b
  have d := test_bound tape (push V) (fun x => V (E z x)) (fun y => u y.1)
    (fun y => b y.1)
  refine sub_le_iff_le_add'.mpr ?_
  rw [test_label,test_label,encoded,test_label]
  rw [test_label] at d
  exact d.trans (add_le_add le_rfl (h.2.2 L g (fun _ => id) (fun _ => id) z))

end PolylogExtractors.Concrete

end

/-! ## Exact samplers and comparisons from the same program families -/

section

open Classical Finset
namespace PolylogExtractors.Concrete

open SplitState
variable {p : Params} {A C a t : ℕ} {d : Bool}

/-- Single-report correctness and privacy, including the explicit exchange followed by
complementing the left state. -/
@[expose] def Once (p : Params) {a : ℕ} (E : Encoder p.n p.m a) (D : Decoder p.n p.m) :=
  Works p E D ∧ CorrectLaw E D ∧ Private (encoded E) p.ℓ (1/(2:ℝ)^p.b) ∧
  ∀ z : Word p.m,
    let W := view D (exchange p.ℓ) (fun _ x => x+1) (fun _ => id)
    tv (marginalLaw (fair a) (fun r => W (E z r))) (marginalLaw (independent p.n) W) ≤ 1/(2:ℝ)^p.b

/-- The feedback sampler also meets the batch hypothesis, with the same
decoder and message laws. -/
@[expose] def Several (p : Params) (d : Bool) (t : ℕ) {a : ℕ}
    (E : Encoder p.n p.m a) (D : Decoder p.n p.m) :=
  ManyWorks p d t E D ∧ CorrectLaw E D ∧ PrivateList p false t (encoded E) D ∧
  ∀ z : Word p.m,
    let W := fun s => (exchange p.ℓ s,history D (ask d) (exchange p.ℓ s) s t)
    tv (marginalLaw (encoded E z) W) (marginalLaw (independent p.n) W) ≤ 1/(2:ℝ)^p.b

/-- Uniform single-report codes satisfying the explicit exchange experiment for all admissible
parameters. -/
@[expose] def Single (A C : ℕ) :=
  Family (fun i : Requests A C => i.val) (fun i => i.val.args) (fun i => Once i.val)

/-- Uniform codes meeting the repeated-report experiment both with and without feedback. -/
@[expose] def Series (A C : ℕ) :=
  ∀ d : Bool, Family (fun i : ManyCases A C d => i.val.1)
    (fun i => i.val.1.args ++ [i.val.2]) (fun i => Several i.val.1 d i.val.2)

theorem single (h : OneReport A) : ∃ C, 1 ≤ C ∧ Single A C ∧ Converse := by
  obtain ⟨⟨C,c,t,E,D,w,r⟩,b⟩ := h
  exact ⟨C,c,⟨t,E,D,fun i => ⟨w i,correct (w i).2.1,privacy (w i),
    (w i).2.2 _ protocol _ _⟩,r⟩,b⟩

theorem series (h : ManyExplicit A) : ∃ C, 1 ≤ C ∧ Series A C := by
  obtain ⟨C,c,f⟩ := h
  refine ⟨C,c,?_⟩
  intro d
  obtain ⟨t,E,D,w,r⟩ := f d
  refine ⟨t,E,D,?_,r⟩
  intro i
  have b := (w i).2.2
  refine ⟨w i,correct (w i).2.1,?_,b _ protocol _ (permitted d)⟩
  intro L l F g
  exact b L l F (g.imp (by simp) id)

/-- A single-report code exists and its parameters satisfy `m + ℓ + 2b ≤ n+7`. -/
@[expose] def Used (p : Params) :=
  (∃ (a : ℕ) (E : Encoder p.n p.m a) (D : Decoder p.n p.m), Once p E D) ∧
  p.m+p.ℓ+2*p.b ≤ p.n+7

theorem use_one (u : Single A C) (v : Converse) (r : Room A C p)
    (l : 1 ≤ p.ℓ) : Used p := by
  obtain ⟨a,E,D,g,_⟩ := u
  let i : Requests A C := ⟨p,r⟩
  have h : Once p (E i) (D i) := g i
  exact ⟨⟨_,_,_,h⟩,v _ _ _ _ r.1 r.2.1 l (by have := r.2.2.1;omega)
    _ (D i) h.2.1.1 h.2.1.2 h.2.2.1⟩

theorem use_many (u : Series A C) (r : ManyRoom A C d p t) :
    ∃ (a : ℕ) (E : Encoder p.n p.m a) (D : Decoder p.n p.m), Several p d t E D := by
  obtain ⟨_,_,_,g,_⟩ := u d
  exact ⟨_,_,_,g ⟨(p,t),r⟩⟩

end PolylogExtractors.Concrete

end
