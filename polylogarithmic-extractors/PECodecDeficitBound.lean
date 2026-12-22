module

public import PEBookReports
public import PECodecCheckRare

public section
noncomputable section

/-! # One local symbol for every common value and one for all others -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Heavy
variable {X Y : Type} [Fintype X] [Fintype Y] {μ : X → ℝ} {ν : Y → ℝ}
  {k r : ℕ}

/-- Reveal the local value only when its marginal mass exceeds 2^−r. -/
@[expose] def label {A : Type} (μ : X → ℝ) (P : X → A) (r : ℕ) (x : X) :=
  if 1/(2:ℝ)^r < marginalLaw μ P (P x) then some (P x) else none

/-- Inputs whose local value has marginal probability at most 2^−r. -/
@[expose] def rest {A : Type} (μ : X → ℝ) (P : X → A) (r : ℕ) :=
  univ.filter fun x => label μ P r x = none

omit [Fintype Y] in
theorem got {A : Type} {P : X → A} {x : X} {z : A} (e : label μ P r x = some z) : P x = z := by
  unfold label at e
  split at e
  · exact Option.some.inj e
  contradiction

omit [Fintype Y] in
theorem skip {A : Type} {P : X → A} {x : X} : x ∈ rest μ P r ↔ label μ P r x = none :=
  mem_filter.trans (and_iff_right (mem_univ _))

omit [Fintype Y] in
theorem light {m : ℕ} (μ : X → ℝ) (P : X → Word m) (r : ℕ) :
    Replace.Light μ (rest μ P r) P r := by
  intro x e
  have u := skip.mp e
  unfold label at u
  split at u
  · contradiction
  next h => exact le_of_not_gt h

omit [Fintype Y] in
theorem count {A : Type} [Fintype A] (a : Source μ k) (P : X → A) (r : ℕ) :
    (names (label μ P r)).card ≤ 2^(r+1) := by
  have e : names (label μ P r) ⊆ insert none ((Net.heavy μ r P).image some) := by
    intro z hz
    obtain ⟨x,rfl⟩ := named.mp hz
    rw [label]
    split
    next h => exact mem_insert.mpr (.inr (mem_image.mpr
      ⟨_,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩))
    exact mem_insert_self _ _
  have t := card_image_le (s := Net.heavy μ r P) (f := some)
  refine (card_le_card e).trans ((card_insert_le _ _).trans ?_)
  have u := t.trans (Net.short a r P)
  have v : 0 < (2:ℕ)^r := by positivity
  rw [pow_succ]
  omega

theorem exchange {A S : Type} [Fintype A] [Fintype S] (a : Source μ k) (b : Source ν k)
    (P : X → A) (Q : Y → S) (r : ℕ) :
    Budget (fun x y => (label μ P r x, label ν Q r y)) (r+1) (r+1) :=
  Budget.exchange (count a P r) (count b Q r)

end Heavy

end PolylogExtractors.SplitState

end

/-! ## Replacing a pair of unlikely answers by rejection -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Heavy
variable {p : Format} {B : Machine p} {X Y : Type} [Fintype X] [Fintype Y]
    {μ : X → ℝ} {ν : Y → ℝ} {P : X → p.Response} {Q : Y → p.Response} {h k : ℕ}

/-- Replace the test by c whenever both local values have probability at most 2^−r. -/
@[expose] def masked {A S : Type} (μ : X → ℝ) (ν : Y → ℝ) (P : X → A) (Q : Y → S) (r : ℕ)
    (W : A → S → ℝ) (c : ℝ) (x : X) (y : Y) :=
  if label μ P r x = none ∧ label ν Q r y = none then c else W (P x) (Q y)

theorem localTest {A S : Type} {R : X → A} {U : Y → S} {W : A → S → ℝ} {c : ℝ}
    (r : ℕ) (hw : ∀ x y, 0 ≤ W x y ∧ W x y ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1) :
    LeafTest (fun x y => (label μ R r x,label ν U r y)) (masked μ ν R U r W c) := by
  rintro ⟨x,y⟩
  cases x with
  | some a =>
    right
    refine ⟨fun i => W a (U i),fun i => hw _ _,?_⟩
    intro i j u
    have v := (Prod.mk.inj u).1
    simp [masked,v,got v]
  | none =>
    left
    cases y with
    | none =>
      refine ⟨fun _ => c,fun _ => hc,?_⟩
      intro i j u
      obtain ⟨a,b⟩ := Prod.mk.inj u
      simp [masked,a,b]
    | some b =>
      refine ⟨fun i => W (R i) b,fun i => hw _ _,?_⟩
      intro i j e
      have u := (Prod.mk.inj e).2
      simp [masked,u,got u]

theorem moved (B : Machine p) (P : X → p.Response) (Q : Y → p.Response)
    (T : Option (Word p.m) → ℝ) (e : unitTest T) (r : ℕ)
    (s : Word p.d) (z : Option (Word p.d)) (k : Word p.d) (m : Option (Word p.d))
    (x : X) (y : Y) :
    strike s z k m (T (B.test (P x) (Q y))) ≤ strike s z k m
      (masked μ ν P Q r (fun a b => T (B.test a b)) (T none) x y) +
      (if x ∈ rest μ P r ∧ y ∈ rest ν Q r then B.pass (P x) (Q y) else 0) := by
  simp only [masked,skip]
  split
  · by_cases w : B.test (P x) (Q y) = none
    · simp [Machine.pass,w]
    rw [Machine.pass,ite_eq_right w]
    exact strike_move _ _ _ _ (e _) (e _)
  rw [add_zero]

end Heavy

end PolylogExtractors.SplitState

end

/-! ## Testing the actual local answers at a guessed changed key -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Machine
variable {p : Format} {B : Machine p} {h k : ℕ} {μ ν : p.State → ℝ}

theorem guessed (u : B.CheckLaw h) (w : KeyLaw (p := p) B.key h)
    (a : Source μ 0) (b : Source ν 0)
    (x : entropy (p := p) μ k) (y : entropy (p := p) ν k)
    (l : 3*p.a ≤ h) (e : 3*h+(2*h+1+p.a) ≤ k)
    (f g : Change p) (s : Word p.d) (z : Option (Word p.d))
    (P Q : p.State → p.Response) (T : Option (Word p.m) → ℝ) (ht : unitTest T) :
    mean μ ν (fun i j => strike s z (B.key i j) (keyReport (p := p) B.key f g i j)
      (T (B.test (P i) (Q j)))) ≤ 10*(1/(2:ℝ)^p.a) := by
  let W := fun i j => T (B.test i j)
  let V := Heavy.masked μ ν P Q (2*h) W (T none)
  have hv (i j) : 0 ≤ V i j ∧ V i j ≤ 1 := by
    unfold V Heavy.masked W
    split <;> exact ht _
  have good := w.leaf a b x y f g s z V hv (Heavy.exchange a b P Q (2*h)) e
    (Heavy.localTest _ (fun _ _ => ht _) (ht _))
  have bad := u.rare a b (Heavy.light μ P (2*h)) (Heavy.light ν Q (2*h)) (by omega)
  have t := add_le_add good bad
  rw [← Mean.add,← add_mul] at t
  norm_num only [show (6:ℝ)+4 = 10 by norm_num] at t
  exact (Mean.mono a b fun i j => Heavy.moved B P Q T ht (2*h) s z _ _ i j).trans t

end Machine

end PolylogExtractors.SplitState

end

/-! ## A local state with prescribed index and prescribed answer -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Machine
variable {p : Format} {B : Machine p}

/-- Positive block width q ≥ r and surjective linear index maps at every seed. -/
structure Regular (B : Machine p) : Prop where
  pos : 0 < p.q
  room : p.r ≤ p.q
  add : ∀ s x y, B.T s (x+y) = B.T s x + B.T s y
  onto : ∀ s, Function.Surjective (B.T s)

/-- Free bits for the block, response preimage and pad of one state. -/
abbrev Coins (p : Format) := Word (p.q-p.r) × Word (p.x-p.M) × Word p.e

/-- Index obtained by applying the seeded map to the state's q-bit block. -/
@[expose] def indexAt (B : Machine p) (s : Word p.d) (X : p.State) := B.T s X.1.2

namespace Regular
variable (b : B.Regular)

/-- Construct a block with index i from the seed and free coordinates. -/
@[expose] def fixIndex (s : Word p.d) (i : Word p.r) (w : Word (p.q-p.r)) :=
  Solve.fill b.pos (B.T s) i w

theorem bijective (s : Word p.d) :
    Function.Bijective (fun z : Word p.r × Word (p.q-p.r) => b.fixIndex s z.1 z.2) :=
  Solve.bijective b.pos b.room (b.add s) (b.onto s)

/-- Recover the free coordinates of a block under the chosen seed. -/
@[expose] def extra (s : Word p.d) (X : p.State) :=
  ((Equiv.ofBijective _ (b.bijective s)).symm X.1.2).2

/-- Construct a state with index i and prescribed response P at index j. -/
@[expose] def draw (s : Word p.d) (i j : Word p.r) (P : p.Response) (w : Coins p) : p.State :=
  let U := b.fixIndex s i w.1
  ((B.prescribe j U P w.2.1,U),w.2.2)

/-- Recover the free bits of a state given seed s and opposite index j. -/
@[expose] def undo (s : Word p.d) (j : Word p.r) (X : p.State) : Coins p :=
  (b.extra s X,B.free j X.1,X.2)

theorem index (s : Word p.d) (i j : Word p.r) (P : p.Response) (w : Coins p) :
    B.indexAt s (b.draw s i j P w) = i :=
  Solve.solved b.pos b.room (b.add s) (b.onto s) _ _

theorem answer (s : Word p.d) (i j : Word p.r) (P : p.Response) (w : Coins p) :
    B.H j (b.draw s i j P w).1 = P := B.dictated _ _ _ _

theorem returned (s : Word p.d) (i j : Word p.r) (P : p.Response) (w : Coins p) :
    b.undo s j (b.draw s i j P w) = w := by
  have t : b.extra s (b.draw s i j P w) = w.1 :=
    congrArg Prod.snd ((Equiv.ofBijective _ (b.bijective s)).symm_apply_apply (i,w.1))
  rw [undo,t]
  simp only [draw,B.free_after]

theorem back (s : Word p.d) (j : Word p.r) (X : p.State) :
    b.draw s (B.indexAt s X) j (B.H j X.1) (b.undo s j X) = X := by
  have t : b.fixIndex s (B.indexAt s X) (b.extra s X) = X.1.2 := by
    rcases X with ⟨⟨x,u⟩,a⟩
    obtain ⟨⟨i,r⟩,rfl⟩ := (b.bijective s).2 u
    have z := Solve.solved b.pos b.room (b.add s) (b.onto s) i r
    have e := (Equiv.ofBijective _ (b.bijective s)).symm_apply_apply (i,r)
    exact congrArg₂ (b.fixIndex s) z (congrArg Prod.snd e)
  simp only [draw,undo,t,B.recover]

end Regular
end Machine

end PolylogExtractors.SplitState

end

/-! ## The view at a specified changed key -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Machine
variable {p : Format} {B : Machine p} {h k : ℕ} {μ ν : p.State → ℝ}

/-- Marker for an unchanged pair, otherwise the decoder result on the transformed states. -/
@[expose] def response (B : Machine p) (f g : Change p) (x y : p.State) : Report p.m :=
  if f x = x ∧ g y = y then none else some (B.decode (f x) (g y))

/-- Both indices computed under the proposed changed key, using zero for the marker. -/
@[expose] def offer (B : Machine p) (d : Option (Word p.d)) (x y : p.State) :=
  (B.indexAt (d.getD 0) x,B.indexAt (d.getD 0) y)

/-- Test the unchanged marker or the decoded result according to the proposed key report. -/
@[expose] def result (d : Option (Word p.d)) (T : Report p.m → ℝ) (u : Option (Word p.m)) :=
  if d = none then T none else T (some u)

theorem change_view (B : Machine p) (f g : Change p) (T : Report p.m → ℝ)
    (s : Word p.d) (z : Option (Word p.d)) (x y : p.State) (i j : Word p.r)
    (e : B.offer z (f x) (g y) = (i,j)) :
    strike s z (B.key x y) (keyReport (p := p) B.key f g x y) (T (B.response f g x y)) =
    strike s z (B.key x y) (keyReport (p := p) B.key f g x y)
      (result (p := p) z T (B.test (B.H j (f x).1) (B.H i (g y).1))) := by
  by_cases a : keyReport (p := p) B.key f g x y = z
  · subst z
    by_cases h : f x = x ∧ g y = y
    · simp only [response,result,keyReport,ite_eq_left h,↓reduceIte]
    rw [keyReport,ite_eq_right h] at e
    change (B.T (B.key (f x) (g y)) (f x).1.2,B.T (B.key (f x) (g y)) (g y).1.2) = (i,j) at e
    obtain ⟨q,r⟩ := Prod.mk.inj e
    subst i j
    simp only [response,result,keyReport,ite_eq_right h,ite_eq_right
      (show ¬(some (B.key (f x) (g y))) = none by simp),
      decode,decodeAt,answerAt]
  simp only [strike,ite_eq_right a]

end Machine

end PolylogExtractors.SplitState

end

/-! ## A single offered key, with the transcript disclosed -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Machine
variable {p : Format} {B : Machine p} {h k : ℕ} {μ ν : p.State → ℝ}
variable {T : Type} [Fintype T] {c : ℕ} {H : p.State → p.State → T}

/-- Evaluate a joint test of the transcript and the report from transcript-dependent changes. -/
@[expose] def watch (B : Machine p) (H : p.State → p.State → T)
    (f g : T → Change p) (U : T → Report p.m → ℝ) (x y : p.State) :=
  U (H x y) (B.response (f (H x y)) (g (H x y)) x y)

theorem one_offer
    (u : B.CheckLaw h) (w : KeyLaw (p := p) B.key h)
    (a : Source μ 0) (b : Source ν 0)
    (x : entropy (p := p) μ k) (y : entropy (p := p) ν k)
    (l : 3*p.a ≤ h) (e : 3*h+(2*h+1+p.a)+(c+p.r+p.a) ≤ k)
    (L : Budget H c c) (f g : T → Change p) (U : T → Report p.m → ℝ)
    (hu : ∀ t, unitTest (U t)) (s : Word p.d) (z : Option (Word p.d)) :
    mean μ ν (fun i j => strike s z (B.key i j)
      (keyReport (p := p) B.key (f (H i j)) (g (H i j)) i j)
      (B.watch H f g U i j)) ≤ 12*(1/(2:ℝ)^p.a) := by
  have D := L.thenRead (g := fun t i j => B.offer z (f t i) (g t j))
    (fun t => Budget.local_words (fun i => B.indexAt (z.getD 0) (f t i))
      (fun j => B.indexAt (z.getD 0) (g t j)))
  rw [show (12:ℝ) = 10+2 by norm_num,add_mul]
  apply D.bound a b p.a (by positivity) (fun _ _ => strike_le _ _ _ _ (hu _ _).1 (hu _ _).2)
  rintro ⟨t,i,j⟩ e₁ e₂
  have ht : unitTest (result (p := p) z (U t)) := by
    intro y
    unfold result
    split <;> exact hu _ _
  refine (D.on_leaf _ _ (t,i,j) ?_).le.trans (guessed u w
    (Boxes.is_source a.1 (Budget.positive e₁)) (Boxes.is_source b.1 (Budget.positive e₂))
    (Budget.loss a x e₁ e) (Budget.loss b y e₂ e) l le_rfl (f t) (g t) s z
    (fun X => B.H j (f t X).1) (fun Y => B.H i (g t Y).1) _ ht)
  intro X Y e'
  obtain ⟨left,right⟩ := Prod.mk.inj e'
  subst t
  exact B.change_view _ _ _ _ _ _ _ _ _ right

end Machine

end PolylogExtractors.SplitState

end

/-! ## Uniform probabilities and the law of a finite sampler -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

variable {X Y R S : Type} [Fintype X] [Fintype Y] [Fintype R] [Fintype S]

/-- Uniform weight of a sampler state. -/
@[expose] def dice (X : Type) [Fintype X] (x : X) := AdviceLift.even x
/-- Output law of a finite sampler driven by uniform input. -/
@[expose] def law (f : X → Y) := marginalLaw (dice X) f

namespace Mean
theorem dice_avg (f : X → ℝ) : ∑ x, dice X x * f x = avg f := by
  rw [avg]
  simp only [dice,AdviceLift.even,mul_one,← mul_sum,div_eq_inv_mul]

theorem dice_source (X : Type) [Fintype X] [Nonempty X] : Source (dice X) 0 :=
  AdviceLift.normalized X

theorem law_source [Nonempty X] (f : X → Y) : Source (law f) 0 :=
  Mosaic.map_source (dice_source X) f

theorem law_avg (f : X → Y) (g : Y → ℝ) :
    ∑ y, law f y * g y = avg fun x => g (f x) :=
  (Compression.moved (dice X) f g).symm.trans (dice_avg _)

omit [Fintype Y] in
theorem law_mass (f : X → Y) (y : Y) :
    law f y = avg fun x => if f x = y then 1 else 0 := by
  rw [← dice_avg]
  simp only [law,marginalLaw,mul_ite,mul_one,mul_zero]

theorem sample (f : X → R) (g : Y → S) (F : R → S → ℝ) :
    mean (law f) (law g) F = avg fun x => avg fun y => F (f x) (g y) := by
  rw [outer]
  simp_rw [law_avg]

theorem uniform (F : X → Y → ℝ) : mean (dice X) (dice Y) F = avg fun x => avg (F x) := by
  rw [outer]
  simp_rw [dice_avg]

omit [Fintype Y] in
theorem compose (f : X → R) (g : R → Y) :
    marginalLaw (law f) g = law (fun x => g (f x)) := by
  funext y
  rw [law_mass,← law_avg f (fun z => if g z = y then 1 else 0)]
  simp only [marginalLaw,mul_ite,mul_one,mul_zero]

end Mean

end PolylogExtractors.SplitState

end

/-! # Uniform independent coordinates for a crossed pair -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Machine
variable {p : Format} {B : Machine p}

namespace Regular
variable (b : B.Regular)

/-- Local index, opposite index and prescribed response for one side. -/
abbrev Point (p : Format) := Word p.r × Word p.r × p.Response
/-- Independent coordinates for two indices, two responses and both sets of free bits. -/
abbrev Full (p : Format) := Point p × p.Response × Coins p × Coins p

/-- Reconstruct both states by using each side's index to prescribe the opposite response. -/
@[expose] def openPair (s : Word p.d) (w : Full p) : p.State × p.State :=
  (b.draw s w.1.1 w.1.2.1 w.1.2.2 w.2.2.1,b.draw s w.1.2.1 w.1.1 w.2.1 w.2.2.2)

/-- Extract the indices, crossed responses and free bits from a state pair. -/
@[expose] def closePair (s : Word p.d) (z : p.State × p.State) : Full p :=
  let i := B.indexAt s z.1
  let j := B.indexAt s z.2
  ((i,j,B.H j z.1.1),B.H i z.2.1,b.undo s j z.1,b.undo s i z.2)

/-- Bijection between independent sampling coordinates and state pairs at fixed seed. -/
@[expose] def exchange (s : Word p.d) : Full p ≃ p.State × p.State where
  toFun := b.openPair s
  invFun := b.closePair s
  left_inv w := by
    simp only [openPair,closePair,b.index,b.answer,b.returned]
  right_inv z := by
    simp only [openPair,closePair,b.back]

theorem event_eq (z : Word p.m) (s : Word p.d) (w : Full p) :
    B.decodeAt s (b.openPair s w).1 (b.openPair s w).2 = some z ↔
    w.2.1 = B.mate z w.1.2.2 := by
  have e (X Y : p.State) : B.answerAt s X Y = B.H (B.indexAt s Y) X.1 := rfl
  rw [decodeAt,mate_iff,e,e]
  simp only [openPair,b.index,b.answer]

/-- Swap indices and choose the unique matching response for message z. -/
@[expose] def rightPoint (B : Machine p) (z : Word p.m) (t : Point p) : Point p :=
  (t.2.1,t.1,B.mate z t.2.2)

/-- Fill one state from free bits with fixed indices and response. -/
@[expose] def sample (s : Word p.d) (t : Point p) := b.draw s t.1 t.2.1 t.2.2

/-- Expected test under uniform indices and matched responses decoding to z at seed s. -/
@[expose] def ideal (z : Word p.m) (s : Word p.d) (F : p.State → p.State → ℝ) :=
  avg fun t : Point p =>
    avg fun x => avg fun y => F (b.sample s t x) (b.sample s (rightPoint B z t) y)

theorem ideal_scalar (z : Word p.m) (s : Word p.d) (c : ℝ) :
    b.ideal z s (fun _ _ => c) = c := by simp only [ideal,Avg.const]

end Regular
end Machine

end PolylogExtractors.SplitState

end

/-! ## The block entropy and product law of each numerical component -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

theorem Mean.ignore {X Y T : Type} [Fintype X] [Fintype Y] [Nonempty Y] (f : X → T) :
    law (fun x : X × Y => f x.1) = law f := by
  funext t
  rw [law_mass,law_mass,Avg.product]
  exact Avg.cong fun x => Avg.const (X := Y) (if f x = t then 1 else 0)

namespace Machine
variable {p : Format} {B : Machine p}

namespace Regular
variable (b : B.Regular)

/-- Law of a state filled uniformly at fixed indices and prescribed response. -/
@[expose] def side (s : Word p.d) (t : Point p) := law (b.sample s t)

theorem source (s : Word p.d) (t : Point p) : Source (b.side s t) 0 :=
  Mean.law_source _

theorem block_entropy (s : Word p.d) (t : Point p) :
    entropy (p := p) (b.side s t) (p.q-p.r) := by
  let U := b.fixIndex s t.1
  have inj : Function.Injective U := fun x y e =>
    (Prod.mk.inj ((b.bijective s).1 (a₁ := (t.1,x)) (a₂ := (t.1,y)) e)).2
  have e : marginalLaw (b.side s t) (block (p := p)) =
      marginalLaw (fair (p.q-p.r)) U := by
    rw [side,Mean.compose]
    have u : dice (Word (p.q-p.r)) = fair (p.q-p.r) := by
      funext i
      rw [dice,AdviceLift.even,TV.card_real]
      rfl
    rw [← u]
    exact Mean.ignore (Y := Word (p.x-p.M) × Word p.e) U
  rw [entropy,e]
  exact Ordered.image_source _ inj le_rfl

theorem product (s : Word p.d) (z : Word p.m) (F : p.State → p.State → ℝ) :
    b.ideal z s F = avg fun t =>
      mean (b.side s t) (b.side s (rightPoint B z t)) F :=
  Avg.cong fun _ => (Mean.sample _ _ _).symm

end Regular
end Machine

end PolylogExtractors.SplitState

end

/-! ## Conditioning a uniform coordinate at one point -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Mean
theorem slice {m : ℕ} {X : Type} [Fintype X] (a : Word m) (F : Word m → X → ℝ) :
    (avg fun z : Word m × X => (if z.1 = a then (2:ℝ)^m else 0) * F z.1 z.2) = avg (F a) := by
  have t : 0 < (2:ℝ)^m := by positivity
  rw [Avg.product]
  refine Eq.trans (Avg.cong fun z => Avg.cmul (if z = a then (2:ℝ)^m else 0) (F z)) ?_
  rw [avg]
  rw [TV.card_real]
  simp only [ite_mul,zero_mul,sum_ite_eq',mem_univ,↓reduceIte]
  field_simp

theorem joint {X Y : Type} [Fintype X] [Fintype Y] (F : X → Y → ℝ) :
    mean (dice X) (dice Y) F = avg fun z : X × Y => F z.1 z.2 :=
  (uniform F).trans (Avg.product (fun z : X × Y => F z.1 z.2)).symm

end Mean

end PolylogExtractors.SplitState

end

/-! ## The exact density on imposing a fixed numerical-seed constraint -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Machine
variable {p : Format} {B : Machine p}

/-- Scaled indicator 2^M of decoding z at s, giving the conditional density under regularity. -/
@[expose] def density (B : Machine p) (z : Word p.m) (s : Word p.d) (X Y : p.State) : ℝ :=
  if B.decodeAt s X Y = some z then (2:ℝ)^p.M else 0

namespace Regular
variable (b : B.Regular)

theorem conditional (s : Word p.d) (z : Word p.m) (F : p.State → p.State → ℝ) :
    mean (dice p.State) (dice p.State) (fun x y => B.density z s x y * F x y) =
      b.ideal z s F := by
  let f (Z : p.State × p.State) := B.density z s Z.1 Z.2 * F Z.1 Z.2
  rw [Mean.joint,← Avg.reindex (b.exchange s) f,Avg.product]
  apply Avg.cong
  intro t
  let W (Q : p.Response) (w : Coins p × Coins p) :=
    F (b.sample s t w.1) (b.draw s t.2.1 t.1 Q w.2)
  have eq := (Mean.slice (B.mate z t.2.2) W).trans (Avg.product (W (B.mate z t.2.2)))
  refine Eq.trans ?_ eq
  apply Avg.cong
  rintro ⟨Q,w⟩
  change B.density z s (b.openPair s (t,Q,w)).1 (b.openPair s (t,Q,w)).2 *
    W Q w = _
  simp only [density,b.event_eq]

end Regular
end Machine

end PolylogExtractors.SplitState

end

/-! ## The likelihood ratio for an actual encoded message -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

private theorem uniform_fibre {X W : Type} [Fintype X] [Fintype W] {H : X → Prop}
    [DecidablePred H] (e : W ≃ {x // H x}) {m : ℕ}
    (count : Fintype.card X = Fintype.card W * 2^m) (F : X → ℝ) :
    (avg fun w => F (e w).val) = avg fun x => (if H x then (2:ℝ)^m else 0) * F x := by
  have s : (∑ w, F (e w).val) = ∑ x, if H x then F x else 0 :=
    (e.sum_comp (fun x => F x.val)).trans ((sum_subtype (univ.filter H)
      (by simp) F).symm.trans (sum_filter _ _))
  rw [avg,avg,count,s,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  simp only [ite_mul,zero_mul]
  simp_rw [← mul_ite_zero,← mul_sum]
  field_simp

namespace Machine
variable {p : Format} (B : Machine p)

theorem tape_card (p : Format) : Fintype.card (p.State × p.State) =
    Fintype.card p.Tape * 2^p.M := by
  rw [Fintype.card_prod,Fintype.card_congr p.stateBits,Fintype.card_congr p.tapeBits,
    TV.card,TV.card,← pow_add,← pow_add,p.length_eq,two_mul]

theorem honest (z : Word p.m) (F : p.State → p.State → ℝ) :
    (avg fun w => F (B.make z w).1 (B.make z w).2) =
      mean (dice p.State) (dice p.State) (fun x y => B.density z (B.key x y) x y * F x y) := by
  obtain ⟨e,g⟩ := B.exact_tape z
  rw [Mean.joint]
  exact (Avg.cong fun w => congrArg (fun q : p.State × p.State => F q.1 q.2)
    (g w).symm).trans (uniform_fibre e (tape_card p) (fun q => F q.1 q.2))

end Machine

end PolylogExtractors.SplitState

end

/-! ## Summing the comparison over all numerical keys -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Machine
variable {p : Format} {B : Machine p}

namespace Regular
variable (b : B.Regular)

theorem actual (z : Word p.m) (F : p.State → p.State → ℝ) :
    (avg fun w => F (B.make z w).1 (B.make z w).2) =
      ∑ s, b.ideal z s (fun x y => if B.key x y = s then F x y else 0) := by
  let C (s : Word p.d) (x y : p.State) :=
    B.density z s x y * (if B.key x y = s then F x y else 0)
  rw [B.honest]
  refine Eq.trans ?_ (sum_congr rfl fun s _ => b.conditional s z
    (fun x y => if B.key x y = s then F x y else 0))
  rw [← Mean.fin _ _ C]
  refine Mean.congr _ _ fun x y => ?_
  simp [C,mul_ite]

theorem subtract (z : Word p.m) (s : Word p.d) (F G : p.State → p.State → ℝ) :
    b.ideal z s (fun x y => F x y - G x y) = b.ideal z s F - b.ideal z s G := by
  simp only [ideal,Avg.sub]

theorem scale (z : Word p.m) (s : Word p.d) (c : ℝ) (F : p.State → p.State → ℝ) :
    b.ideal z s (fun x y => c * F x y) = c * b.ideal z s F := by
  simp only [ideal,Avg.cmul]

theorem real_gap (z : Word p.m) (F : p.State → p.State → ℝ) {δ : ℝ}
    (h : ∀ s, b.ideal z s (fun x y =>
      (if B.key x y = s then F x y else 0) - (1/(2:ℝ)^p.d)*F x y) ≤ δ) :
    (avg fun w => F (B.make z w).1 (B.make z w).2) - (avg fun s => b.ideal z s F) ≤
      2^p.d * δ := by
  rw [b.actual,← Bit.fair_avg,← sum_sub_distrib]
  refine (sum_le_sum (g := fun _ => δ) fun s _ => ?_).trans (le_of_eq ?_)
  · simpa only [fair,subtract,scale] using h s
  rw [sum_const,card_univ,nsmul_eq_mul,TV.card_real]

end Regular
end Machine

end PolylogExtractors.SplitState

end

/-! ## The guessed-key comparison for all transcript-dependent changes -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Machine
variable {p : Format} {B : Machine p} {h k : ℕ} {μ ν : p.State → ℝ}
variable {T : Type} [Fintype T] {c : ℕ} {H : p.State → p.State → T}

theorem all_offers
    (u : B.CheckLaw h) (w : KeyLaw (p := p) B.key h)
    (a : Source μ 0) (b : Source ν 0)
    (x : entropy (p := p) μ k) (y : entropy (p := p) ν k)
    (l : 3*p.a ≤ h) (e : 3*h+(2*h+1+p.a)+(c+p.r+p.a) ≤ k)
    (L : Budget H c c) (f g : T → Change p) (U : T → Report p.m → ℝ)
    (hu : ∀ t, unitTest (U t)) (s : Word p.d) :
    mean μ ν (fun i j =>
      (if B.key i j = s then B.watch H f g U i j else 0) -
        (1/(2:ℝ)^p.d)*B.watch H f g U i j) ≤
      (2^p.d+1)*(12*(1/(2:ℝ)^p.a)) := by
  let F := fun z i j => strike s z (B.key i j)
    (keyReport (p := p) B.key (f (H i j)) (g (H i j)) i j)
    (B.watch H f g U i j)
  have h₁ : ∀ z, mean μ ν (F z) ≤ 12*(1/(2:ℝ)^p.a) :=
    one_offer u w a b x y l e L f g U hu s
  have h₂ := sum_le_sum (s := univ) fun z _ => h₁ z
  rw [← Mean.fin,sum_const,card_univ,nsmul_eq_mul,Fintype.card_option,Nat.cast_add,
    Nat.cast_one,TV.card_real] at h₂
  exact (Mean.congr _ _ (fun i j => by simp [F,strike])).le.trans h₂

theorem count_offers {d a v : ℕ} (e : d+d+5+v ≤ a) :
    (2:ℝ)^d * ((2^d+1)*(12*(1/(2:ℝ)^a))) ≤ 1/(2:ℝ)^v := by
  have h : (1:ℝ) ≤ 2^d := one_le_pow₀ (by norm_num)
  calc
    _ ≤ (2:ℝ)^d * ((2^d+2^d)*(16*(1/(2:ℝ)^a))) := by gcongr; norm_num
    _ = 2^(d+d+5)/(2:ℝ)^a := by rw [pow_add,pow_add]; ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) e

theorem Regular.watch_gap {v : ℕ} (d : B.Regular) (u : B.CheckLaw h) (w : KeyLaw (p := p) B.key h)
    (l : 3*p.a ≤ h) (e : 3*h+(2*h+1+p.a)+(c+p.r+p.a) ≤ p.q-p.r) (m : p.d+p.d+5+v ≤ p.a)
    (L : Budget H c c) (f g : T → Change p) (U : T → Report p.m → ℝ) (hu : ∀ t, unitTest (U t))
    (z : Word p.m) :
    (avg fun t => B.watch H f g U (B.make z t).1 (B.make z t).2) -
      (avg fun s => d.ideal z s (B.watch H f g U)) ≤ 1/(2:ℝ)^v := by
  refine (d.real_gap _ _ ?_).trans (count_offers m)
  intro s
  rw [d.product]
  exact Avg.le fun _ => all_offers u w (d.source _ _) (d.source _ _)
    (d.block_entropy _ _) (d.block_entropy _ _) l e L f g U hu s

end Machine

end PolylogExtractors.SplitState

end

/-! ## A seeded read of a marginal, tested at its own public seed -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Read
variable {X Y : Type} [Fintype X] [Fintype Y]
  {μ : X → ℝ} {ν : Y → ℝ} {n d k m v : ℕ} {δ : ℝ}

/-- Tests given the uniform seed gain at most δ over a fresh uniform output. -/
@[expose] def good (E : Word d → X → Word m) (μ : X → ℝ) (δ : ℝ) :=
  ∀ T : Word d → Word m → ℝ, (∀ r, unitTest (T r)) →
    (avg fun r => ∑ x, μ x * (T r (E r x) - avg (T r))) ≤ δ

theorem marginal {U : X → Word n} {E : Word d → Word n → Word m}
    (s : Readout.Sound E k δ) (h : Source (marginalLaw μ U) k) :
    good (fun r x => E r (U x)) μ δ := by
  intro T ht
  have e := (TV.bounded ht).trans (s _ h)
  rw [Lengths.hash_score] at e
  refine (Avg.cong ?_).le.trans e
  exact fun r => Compression.moved μ U (fun u => T r (E r u) - avg (T r))

theorem left (μ : X → ℝ) (b : Source ν k) (F : X → ℝ) :
    mean μ ν (fun x _ => F x) = ∑ x, μ x * F x := by
  simp only [Mean.outer,← sum_mul,b.2.1,one_mul]

theorem above {E : Word d → Y → Word m} (s : good E ν δ) (a : Source μ 0)
    (T : X → Word d → Word m → ℝ) (ht : ∀ x r, unitTest (T x r)) :
    (avg fun r => mean μ ν (fun x y => T x r (E r y) - avg (T x r))) ≤ δ := by
  rw [← Mean.pull _ _ (fun x y r => T x r (E r y) - avg (T x r)),Mean.outer]
  calc
    _ ≤ ∑ x, μ x * δ := by
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (a.1 _)
      simpa only [Avg.sum,Avg.cmul] using s _ (ht x)
    _ = δ := by rw [← sum_mul,a.2.1,one_mul]

end Read

end PolylogExtractors.SplitState

end

/-! # Changing the seed on the opposite side of a signed comparison -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Read
variable {X Y : Type} [Fintype X] [Fintype Y]
  {μ : X → ℝ} {ν : Y → ℝ} {n d k m v : ℕ} {δ : ℝ}

theorem replace {E : Word d → Y → Word m} (s : good E ν δ) (a : Source μ 0)
    (T : X → Word d → Word m → ℝ) (ht : ∀ x r u, -1 ≤ T x r u ∧ T x r u ≤ 1) :
    (avg fun r => mean μ ν (fun x y => T x r (E r y))) -
      (avg fun r => mean μ ν (fun x _ => avg (T x r))) ≤ 2*δ := by
  have h : ∀ x r, unitTest (fun u => (T x r u + 1) / 2) := by
    intro x r u
    dsimp only
    constructor <;> linarith only [ht x r u]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (above s a _ h)
    (by norm_num : (0:ℝ) ≤ 2))
  rw [← Avg.sub,← Avg.cmul]
  refine Avg.cong fun r => ?_
  rw [← Mean.sub,← Mean.smul]
  refine Mean.congr _ _ fun x y => ?_
  rw [Avg.div,Avg.add,Avg.const]
  ring

theorem centered {Z : Type} [Fintype Z] [Nonempty Z] {f : Z → ℝ} (h : unitTest f) (z : Z) :
    -1 ≤ f z - avg f ∧ f z - avg f ≤ 1 := by
  constructor
  · linarith only [(h z).1,Avg.le (fun u => (h u).2)]
  exact (sub_le_self _ (Avg.nonneg fun u => (h u).1)).trans (h z).2

end Read

end PolylogExtractors.SplitState

end

/-! ## Applying a fresh read after disclosing one local index -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Read
variable {X Y : Type} [Fintype X] [Fintype Y]
  {μ : X → ℝ} {ν : Y → ℝ} {n d k m v : ℕ} {δ : ℝ}

variable {r l : ℕ} {U : X → Word n} {E : Word d → X → Word m}

/-- Seeded extraction error ≤ δ when the U marginal has min-entropy at least l. -/
@[expose] def robust (E : Word d → X → Word m) (U : X → Word n) (l : ℕ) (δ : ℝ) :=
  ∀ μ : X → ℝ, Source (marginalLaw μ U) l → good E μ δ

theorem disclose (s : robust E U l δ) (d₀ : 0 ≤ δ) (a : Source μ 0) (b : Source ν 0)
    (ax : Source (marginalLaw μ U) k) (e : l+(r+v) ≤ k) (G : X → Word r)
    (T : Word r → Word d → Word m → ℝ) (ht : ∀ i j, unitTest (T i j)) :
    mean μ ν (fun x _ => avg fun j => T (G x) j (E j x) - avg (T (G x) j)) ≤
      δ + 2*(1/(2:ℝ)^v) := by
  have L := Budget.left (Y := Y) (Budget.labels G (TV.card _).le)
  refine L.bound a b v d₀ (fun x _ => Avg.le fun j => (centered (ht _ _) _).2) ?_
  intro i e₁ e₂
  have h := s _ (Budget.loss a ax e₁ e) _ (ht i)
  let W := fun x (_ : Y) => avg fun j => T i j (E j x) - avg (T i j)
  refine (L.on_leaf (g := W) _ _ i ?_).le.trans ?_
  · intro x y w
    change G x = i at w
    rw [w]
  unfold W
  rw [left _ (Boxes.is_source b.1 (Budget.positive e₂))]
  simpa only [Avg.sum,Avg.cmul] using h

end Read

end PolylogExtractors.SplitState

end

/-! ## The three marginal guarantees used in the comparison -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

/-- Concatenate the two core blocks, omitting the state pad. -/
@[expose] def coreBits (x : p.State) : Word (p.x + p.q) := Fin.append x.1.1 x.1.2

/-- The concatenated core has min-entropy at least k. -/
@[expose] def rich (μ : p.State → ℝ) (k : ℕ) :=
  Source (marginalLaw μ (coreBits (p := p))) k

/-- Index slack and extraction guarantees for the index, full response and response prefix. -/
structure Clean (B : Machine p) (h v : ℕ) : Prop where
  slack : p.r+(v+3) ≤ h
  index : Read.robust B.indexAt (block (p := p)) (3*h) (1/(2:ℝ)^(v+2))
  full : Read.robust (fun i (x : p.State) => B.H i x.1)
    (coreBits (p := p)) (p.M+h) (1/(2:ℝ)^(v+2))
  early : Read.robust (fun i (x : p.State) => window (3*h) 0 (B.H i x.1))
    (coreBits (p := p)) (4*h) (1/(2:ℝ)^(v+2))

theorem robust_of_sound {X : Type} [Fintype X] {d n : ℕ}
    {E : Word d → Word n → Word m} {δ : ℝ} (U : X → Word n) (e : Readout.Sound E k δ) :
    Read.robust (fun i x => E i (U x)) U k δ :=
  fun μ h => Read.marginal (μ := μ) (U := U) e h

theorem clean_of_sound {E : Word p.r → Word (p.x + p.q) → Word p.M}
    (f : B.H = fun r x => E r (Fin.append x.1 x.2)) (e : p.r+(v+3) ≤ h)
    (u : Readout.Sound B.T (3*h) (1/(2:ℝ)^(v+2)))
    (g : Readout.Sound E (p.M+h) (1/(2:ℝ)^(v+2)))
    (a : Readout.Sound (fun i x => window (3*h) 0 (E i x)) (4*h) (1/(2:ℝ)^(v+2))) :
    B.Clean h v := by
  have i := robust_of_sound (block (p := p)) u
  have j := robust_of_sound (coreBits (p := p)) g
  have w := robust_of_sound (coreBits (p := p)) a
  refine ⟨e, i, ?_, ?_⟩
  · rw [f]
    exact j
  rw [f]
  exact w

theorem clean_of_valid {A : ℕ} {a : JointCells.Kit A} (w : Index.Valid a p h v)
    (f : B.T = w.T) (g : B.H = w.H) : B.Clean h v := by
  apply clean_of_sound (E := w.longRead) g (by have := w.spare; have := w.wide; omega)
    _ w.long_ok.2 w.long_first
  rw [f]
  exact w.T_ok.2

end Machine

end PolylogExtractors.SplitState

end

/-! ## The two public indices may remain visible in a crossed read -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

/-- Test of a response projection given the seed and both public indices. -/
abbrev Lens (p : Format) (m : ℕ) := Word p.d → Word p.r → Word p.r → Word m → ℝ

/-- The projected response has error ≤ 2^−v given the uniform seed and both indices. -/
@[expose] def crossed (B : Machine p) (μ ν : p.State → ℝ) (π : p.Response → Word m) (v : ℕ) :=
  ∀ T : Lens p m, (∀ s i j, unitTest (T s i j)) →
    (avg fun s => mean μ ν (fun x y =>
      T s (B.indexAt s x) (B.indexAt s y) (π (B.answerAt s x y)) -
        avg (T s (B.indexAt s x) (B.indexAt s y)))) ≤ 1/(2:ℝ)^v

theorem Clean.cross (g : B.Clean h v) (a : Source μ 0) (b : Source ν 0)
    (x : rich (p := p) μ k) (y : entropy (p := p) ν (3*h))
    (π : p.Response → Word m)
    (E : Read.robust (fun j (x : p.State) => π (B.H j x.1))
      (coreBits (p := p)) l (1/(2:ℝ)^(v+2))) (e : l+h ≤ k) :
    B.crossed μ ν π v := by
  intro T ht
  let F := fun (x : p.State) s j =>
    T s (B.indexAt s x) j (π (B.H j x.1)) - avg (T s (B.indexAt s x) j)
  have h₁ := Read.replace (g.index _ y) a F (fun _ _ _ => Read.centered (ht _ _ _) _)
  have h₂ : (avg fun s => mean μ ν (fun x _ => avg (F x s))) ≤
      1/(2:ℝ)^(v+2)+2*(1/(2:ℝ)^(v+3)) :=
    Avg.le fun s => Read.disclose E (by positivity) a b x
      (le_trans (Nat.add_le_add_left g.slack _) e) (B.indexAt s) (T s) (ht s)
  refine (sub_le_iff_le_add.mp h₁).trans ((add_le_add le_rfl h₂).trans ?_)
  rw [pow_add,pow_add]
  field_simp
  norm_num

theorem Clean.answer (g : B.Clean h v) (a : Source μ 0) (b : Source ν 0)
    (x : rich (p := p) μ (p.M+2*h)) (y : entropy (p := p) ν (3*h)) :
    B.crossed μ ν id v :=
  g.cross a b x y id g.full (by omega)

theorem Clean.first (g : B.Clean h v) (a : Source μ 0) (b : Source ν 0)
    (x : rich (p := p) μ (5*h)) (y : entropy (p := p) ν (3*h)) :
    B.crossed μ ν (window (3*h) 0) v :=
  g.cross a b x y _ g.early (by omega)

end Machine

end PolylogExtractors.SplitState

end

/-! ## Capping the deficit on each first index -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Deficit
variable {X I : Type} [Fintype X] {m : ℕ} {μ : X → ℝ} {w : X → I}

/-- One minus 2^m times the indicator that the two words agree. -/
@[expose] def diff (P Q : Word m) : ℝ := 1 - (if Q = P then (2:ℝ)^m else 0)

/-- Fiber mass minus 2^m times the mass producing y in that fiber. -/
@[expose] def bill (μ : X → ℝ) (w : X → I) (P : X → Word m) (i : I) (y : Word m) :=
  ∑ x, if w x = i then μ x * diff (P x) y else 0

/-- Indicator that y has at most its uniform share of the fiber mass. -/
@[expose] def keep (μ : X → ℝ) (w : X → I) (P : X → Word m) (i : I) (y : Word m) : ℝ :=
  if 0 ≤ bill μ w P i y then 1 else 0

/-- Positive part of the scaled shortfall at index i and word y. -/
@[expose] def test (μ : X → ℝ) (w : X → I) (P : X → Word m) (i : I) (y : Word m) :=
  bill μ w P i y * keep μ w P i y

theorem pay (μ : X → ℝ) (w : X → I) (P : X → Word m) (i : I) (y : Word m)
    {t : ℝ} (h : 0 ≤ t ∧ t ≤ 1) : bill μ w P i y * t ≤ test μ w P i y := by
  rw [test,keep]
  split
  · next e => exact mul_le_mul_of_nonneg_left h.2 e
  next e => exact mul_le_mul_of_nonpos_left h.1 (le_of_not_ge e)

theorem unit (a : Source μ 0) (w : X → I) (P : X → Word m) (i : I) (y : Word m) :
    0 ≤ test μ w P i y ∧ test μ w P i y ≤ marginalLaw μ w i := by
  rw [test,keep]
  split
  · next h =>
    rw [mul_one]
    refine ⟨h,sum_le_sum fun x _ => ?_⟩
    by_cases hi : w x = i
    · simp only [ite_eq_left hi]
      exact mul_le_of_le_one_right (a.1 x) (sub_le_self _ (by split <;> positivity))
    simp only [ite_eq_right hi,le_refl]
  rw [mul_zero]
  exact ⟨le_rfl,Net.marg_pos a.1 _ _⟩

theorem under [Fintype I] (μ : X → ℝ) (w : X → I) (P : X → Word m) (Q : I → Word m)
    {t : ℝ} (h : 0 ≤ t ∧ t ≤ 1) :
    (∑ x, μ x * (diff (P x) (Q (w x)) * t)) ≤ ∑ i, test μ w P i (Q i) := by
  refine le_trans (le_of_eq ?_) (sum_le_sum fun i _ => pay μ w P i (Q i) h)
  simp only [bill,sum_mul]
  rw [sum_comm (s := univ (α := I))]
  simp [ite_mul,mul_assoc]

end Deficit

end PolylogExtractors.SplitState

end

/-! ## Averaging the capped deficit uses the complementary first test -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Deficit
variable {X I : Type} [Fintype X] {m : ℕ} {μ : X → ℝ} {w : X → I}

theorem diff_score (π : Word m ≃ Word m) (P : Word m) (F : Word m → ℝ) :
    (avg fun Q => diff (π P) Q * F Q) =
      (1-F (π P)) - avg (fun Q => 1-F (π Q)) := by
  have e : (avg fun Q => (if Q = π P then (2:ℝ)^m else 0)*F Q) = F (π P) := by
    rw [avg,TV.card_real]
    simp only [ite_mul,zero_mul,sum_ite_eq',mem_univ,↓reduceIte]
    field_simp
  simp only [diff,sub_mul,one_mul,Avg.sub,Avg.const,e,Avg.reindex π F]
  ring

theorem flipped [Fintype I] (μ : X → ℝ) (w : X → I) (P : X → Word m)
    (π : Word m ≃ Word m) :
    let F := keep μ w (π ∘ P)
    (∑ i, avg (test μ w (π ∘ P) i)) =
      ∑ x, μ x * ((1-F (w x) (π (P x))) - avg (fun Q => 1-F (w x) (π Q))) := by
  let F := keep μ w (π ∘ P)
  change (∑ i, avg (fun Q => bill μ w (π ∘ P) i Q * F i Q)) = _
  simp only [← Avg.sum,bill,sum_mul]
  rw [Avg.cong (g := fun Q => ∑ x, μ x * (diff (π (P x)) Q * F (w x) Q)) ?_]
  · simp only [Avg.sum,Avg.cmul,diff_score π _ (F _)]
    rfl
  intro Q
  rw [sum_comm]
  simp [ite_mul,mul_assoc]

theorem reverse_unit (μ : X → ℝ) (w : X → I) (P : X → Word m) (i : I)
    (π : Word m ≃ Word m) : unitTest (fun Q => 1 - keep μ w (π ∘ P) i (π Q)) := by
  intro Q
  simp only [keep]
  split <;> norm_num

end Deficit

end PolylogExtractors.SplitState

end

/-! ## The two bounded tests, one for each orientation -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

namespace Separation
variable (B : Machine p) (μ : p.State → ℝ) (π : p.Response ≃ p.Response)

/-- Local response obtained by reading the state core at the supplied index. -/
@[expose] def read (B : Machine p) (i : Word p.r) (x : p.State) := B.H i x.1

/-- First test detecting excess mass at the permuted response within the index fiber. -/
@[expose] def first : Lens p p.M := fun s i j P =>
  1 - Deficit.keep μ (B.indexAt s) (π ∘ read B j) i (π P)

/-- Reverse test measuring the positive deficit of the permuted response at fixed indices. -/
@[expose] def second : Lens p p.M := fun s j i =>
  Deficit.test μ (B.indexAt s) (π ∘ read B j) i

theorem first_ok (s : Word p.d) (i j : Word p.r) : unitTest (first B μ π s i j) :=
  Deficit.reverse_unit μ (B.indexAt s) (read B j) i π

/-- Divide the reverse deficit by index mass, returning zero when that mass vanishes. -/
@[expose] def normalized : Lens p p.M := fun s j i Q =>
  second B μ π s j i Q / marginalLaw μ (B.indexAt s) i

theorem normalized_ok (a : Source μ 0) (s : Word p.d) (j i : Word p.r) :
    unitTest (normalized B μ π s j i) := by
  intro Q
  obtain ⟨x,y⟩ := Deficit.unit a (B.indexAt s) (π ∘ read B j) i Q
  exact ⟨div_nonneg x (x.trans y),div_le_one_of_le₀ y (x.trans y)⟩

theorem pay (a : Source μ 0) (s : Word p.d) (j i : Word p.r) (Q : p.Response) :
    marginalLaw μ (B.indexAt s) i * normalized B μ π s j i Q = second B μ π s j i Q := by
  obtain ⟨x,y⟩ := Deficit.unit a (B.indexAt s) (π ∘ read B j) i Q
  by_cases e : marginalLaw μ (B.indexAt s) i = 0
  · rw [e,zero_mul]
    exact le_antisymm x (y.trans e.le)
  exact mul_div_cancel₀ _ e

/-- Crossed response test minus its uniform mean at the same seed and indices. -/
@[expose] def contrast (B : Machine p) (T : Lens p p.M) (s : Word p.d) (x y : p.State) :=
  T s (B.indexAt s x) (B.indexAt s y) (B.answerAt s x y) -
    avg (T s (B.indexAt s x) (B.indexAt s y))

theorem combined (s : Word p.d) (y : p.State) {t : ℝ} (h : 0 ≤ t ∧ t ≤ 1) :
    (∑ x, μ x * (Deficit.diff (π (B.answerAt s x y)) (B.answerAt s y x) * t)) ≤
      (∑ x, μ x * contrast B (first B μ π) s x y) +
      ∑ i, (second B μ π s (B.indexAt s y) i (B.H i y.1) -
        avg (second B μ π s (B.indexAt s y) i)) := by
  have e : (∑ i, avg (second B μ π s (B.indexAt s y) i)) =
      ∑ x, μ x * contrast B (first B μ π) s x y :=
    Deficit.flipped μ (B.indexAt s) (read B (B.indexAt s y)) π
  rw [sum_sub_distrib,← e,add_sub_cancel]
  exact Deficit.under μ (B.indexAt s) (π ∘ read B (B.indexAt s y)) (fun i => B.H i y.1) h

end Separation
end Machine

end PolylogExtractors.SplitState

end

/-! ## The deficit of a permutation constraint seen from one side -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

namespace Separation
variable (B : Machine p) (μ : p.State → ℝ) (π : p.Response ≃ p.Response)

theorem normalized_sum (a : Source μ 0) (s : Word p.d) (y : p.State) :
    (∑ x, μ x * contrast B (normalized B μ π) s y x) =
      ∑ i, (second B μ π s (B.indexAt s y) i (B.H i y.1) -
        avg (second B μ π s (B.indexAt s y) i)) := by
  let T := normalized B μ π s (B.indexAt s y)
  refine (Compression.moved μ (B.indexAt s) (fun i => T i (B.H i y.1) - avg (T i))).trans ?_
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sub,← Avg.cmul]
  simp only [T,pay B μ π a]

theorem viewpoint (a : Source μ 0) (b : Source ν 0) (s : Word p.d)
    {F : p.State → ℝ} (h : unitTest F) :
    mean μ ν (fun x y =>
      Deficit.diff (π (B.answerAt s x y)) (B.answerAt s y x) * F y) ≤
      mean μ ν (contrast B (first B μ π) s) + mean ν μ (contrast B (normalized B μ π) s) := by
  rw [Mean.swap,Mean.swap μ ν,Mean.outer,Mean.outer,Mean.outer,← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_add,normalized_sum _ μ π a]
  exact mul_le_mul_of_nonneg_left (combined B μ π s y (h y)) (b.1 y)

theorem retained (a : Source μ 0) (b : Source ν 0)
    (x : B.crossed μ ν id v) (y : B.crossed ν μ id v)
    {F : Word p.d → p.State → ℝ} (h : ∀ s, unitTest (F s)) :
    (avg fun s => mean μ ν (fun x y =>
      Deficit.diff (π (B.answerAt s x y)) (B.answerAt s y x) * F s y)) ≤
      2 * (1/(2:ℝ)^v) := by
  refine (Avg.mono fun s => viewpoint B μ π a b s (h s)).trans ?_
  rw [Avg.add,two_mul]
  exact add_le_add (x _ (first_ok B μ π)) (y _ (normalized_ok B μ π a))

end Separation
end Machine

end PolylogExtractors.SplitState

end
