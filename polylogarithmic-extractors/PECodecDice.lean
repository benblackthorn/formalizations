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

@[expose] def label {A : Type} (μ : X → ℝ) (P : X → A) (r : ℕ) (x : X) :=
  if 1/(2:ℝ)^r < marginalLaw μ P (P x) then some (P x) else none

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

structure Regular (B : Machine p) : Prop where
  pos : 0 < p.q
  room : p.r ≤ p.q
  add : ∀ s x y, B.T s (x+y) = B.T s x + B.T s y
  onto : ∀ s, Function.Surjective (B.T s)

abbrev Coins (p : Format) := Word (p.q-p.r) × Word (p.x-p.M) × Word p.e

@[expose] def indexAt (B : Machine p) (s : Word p.d) (X : p.State) := B.T s X.1.2

namespace Regular
variable (b : B.Regular)

@[expose] def fixIndex (s : Word p.d) (i : Word p.r) (w : Word (p.q-p.r)) :=
  Solve.fill b.pos (B.T s) i w

theorem bijective (s : Word p.d) :
    Function.Bijective (fun z : Word p.r × Word (p.q-p.r) => b.fixIndex s z.1 z.2) :=
  Solve.bijective b.pos b.room (b.add s) (b.onto s)

@[expose] def extra (s : Word p.d) (X : p.State) :=
  ((Equiv.ofBijective _ (b.bijective s)).symm X.1.2).2

@[expose] def draw (s : Word p.d) (i j : Word p.r) (P : p.Response) (w : Coins p) : p.State :=
  let U := b.fixIndex s i w.1
  ((B.prescribe j U P w.2.1,U),w.2.2)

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

@[expose] def response (B : Machine p) (f g : Change p) (x y : p.State) : Report p.m :=
  if f x = x ∧ g y = y then none else some (B.decode (f x) (g y))

@[expose] def offer (B : Machine p) (d : Option (Word p.d)) (x y : p.State) :=
  (B.indexAt (d.getD 0) x,B.indexAt (d.getD 0) y)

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
