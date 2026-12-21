module

public import PECodecParts

public section
noncomputable section

/-! # Communication after at least one block has been sent -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

namespace Split
variable (w : B.Split) (u : Option (Word p.q) × Option (Word p.q))

@[expose] def shared (x y : p.State) :=
  match u.1 with
  | some a => w.value a (block (p := p) y)
  | none => w.value (block (p := p) x) (u.2.getD 0)

@[expose] def exchange (x y : p.State) : Parts p :=
  let t := w.shared u x y
  (t, w.left t x, w.right t y)

theorem cost :
    Budget (w.exchange u) (4*p.e) (4*p.e) := by
  let k := p.e+(p.e+p.e)
  have e := TV.card k
  have a : Budget (w.shared u) k k := by
    rcases u with ⟨x,y⟩
    cases x with
    | none =>
      exact (Budget.left (Budget.labels (fun i => w.value
        (block (p := p) i) (y.getD 0)) e.le)).relax le_rfl (Nat.zero_le _)
    | some z =>
      exact (Budget.right (Budget.labels (fun i => w.value z
        (block (p := p) i)) e.le)).relax (Nat.zero_le _) le_rfl
  have h := a.thenRead (g := fun t x y => (w.left t x,w.right t y))
    (fun t => Budget.local_words (w.left t) (w.right t))
  rw [show k+p.e = 4*p.e by unfold k; omega] at h
  exact h

theorem exact_key {x y : p.State} (h : ¬(u.1 = none ∧ u.2 = none))
    (a : ∀ z, u.1 = some z → block (p := p) x = z)
    (b : ∀ z, u.2 = some z → block (p := p) y = z) :
    w.combine (w.exchange u x y) = B.key x y := by
  have eq : w.shared u x y = w.value (block (p := p) x) (block (p := p) y) := by
    rcases u with ⟨i,j⟩
    cases i with
    | none =>
      cases j with
      | none => exact False.elim (h ⟨rfl,rfl⟩)
      | some t => exact congrArg (w.value _) (b t rfl).symm
    | some t => exact congrArg (fun z => w.value z _) (a t rfl).symm
  simp only [exchange,eq,w.equation]

end Split
end Machine

end PolylogExtractors.SplitState

end

/-! ## Exchanging the two heavy labels at a given transcript -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

namespace Trap
open Budget Regular
variable {T : Type} [Fintype T] {c z : ℕ} {H : p.State → p.State → T}
    {P Q : T → p.State → Word m} {A : T → p.State → p.State → ℝ} {δ : ℝ}

abbrev Flags (m : ℕ) := Option (Word m) × Option (Word m)

@[expose] def empty (u : Flags m) := u.1 = none ∧ u.2 = none

@[expose] def speak (H : p.State → p.State → T)
    (P : T → p.State → Word m) (z : ℕ) (t : T) :=
  Heavy.label (initial (p := p) H t) (P t) z

@[expose] def send (H : p.State → p.State → T)
    (P Q : T → p.State → Word m) (z : ℕ) (x y : p.State) :=
  (H x y, speak H P z (H x y) x, speak (fun j i => H i j) Q z (H x y) y)

omit [Fintype T] in
theorem send_budget (L : Budget H c c) (P Q : T → p.State → Word m) (z : ℕ) :
    Budget (send H P Q z) (c+(z+1)) (c+(z+1)) := by
  have h := Mean.dice_source p.State
  refine L.thenRead (g := fun t x y => (speak H P z t x,speak (fun j i => H i j) Q z t y)) ?_
  exact fun t => Heavy.exchange (inside_source h _) (inside_source h _) (P t) (Q t) _

omit [Fintype T] in
theorem error_eq (x y : p.State) :
    error H P Q A z x y = if empty (send H P Q z x y).2 then A (H x y) x y else 0 := by
  simp only [error,empty,send,light,Heavy.skip,speak]
  congr 1

end Trap
end Machine

end PolylogExtractors.SplitState

end

/-! ## The first round of local exchanges, including the unchanged flags -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

namespace Relay
open Trap
variable {T : Type} [Fintype T] {c n : ℕ}
  (w : B.Split) (H : p.State → p.State → T) (f g : T → Change p) (h : ℕ)

abbrev Mark (T : Type) := T × Bool × Bool
abbrev Row (T : Type) (p : Format) := Mark T × Flags p.q
abbrev Seeded (T : Type) (p : Format) := Row T p × Parts p
abbrev IndexPair (T : Type) (p : Format) := Seeded T p × Word p.r × Word p.r
abbrev Final (T : Type) (p : Format) := IndexPair T p × Flags p.M

@[expose] def mark (x y : p.State) : Mark T :=
  (H x y,decide (f (H x y) x = x),decide (g (H x y) y = y))

@[expose] def label (f : T → Change p) (t : Mark T) :=
  block (p := p) ∘ f t.1

@[expose] def step (x y : p.State) : Row T p :=
  send (mark H f g) (label f) (label g) (9*h) x y

@[expose] def seeded (x y : p.State) : Seeded T p :=
  let r := step H f g h x y
  (r, w.exchange r.2 (f r.1.1 x) (g r.1.1 y))

@[expose] def sent (t : Seeded T p) (x y : p.State) :=
  B.offer (some (w.combine t.2)) (f t.1.1.1 x) (g t.1.1.1 y)

@[expose] def recorded (x y : p.State) : IndexPair T p :=
  let t := seeded w H f g h x y
  (t, sent w f g t x y)

@[expose] def left (B : Machine p) (f : T → Change p) (t : IndexPair T p) (x : p.State) :=
  B.H t.2.2 (f t.1.1.1.1 x).1

@[expose] def right (B : Machine p) (g : T → Change p) (t : IndexPair T p) (y : p.State) :=
  B.H t.2.1 (g t.1.1.1.1 y).1

@[expose] def final (x y : p.State) : Final T p :=
  send (recorded w H f g h) (left B f) (right B g) (2*h) x y

end Relay
end Machine

end PolylogExtractors.SplitState

end

/-! ## The transcript budget of an adaptive bit protocol -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Budget
variable {a b n : ℕ}

private theorem headTail {i j : ZMod 2} {u v : Word a} (h : prepend i u = prepend j v) :
    i = j ∧ u = v := by
  exact ⟨congrFun h 0,funext fun k => congrFun h k.succ⟩

private theorem addLeft :
    Function.Injective (fun z : ZMod 2 × Word a × Word b => (prepend z.1 z.2.1,z.2.2)) := by
  rintro ⟨x,u,v⟩ ⟨y,s,t⟩ h
  obtain ⟨d,e⟩ := Prod.mk.inj h
  obtain ⟨f,g⟩ := headTail d
  exact Prod.ext f (Prod.ext g e)

private theorem addRight :
    Function.Injective (fun z : ZMod 2 × Word a × Word b => (z.2.1,prepend z.1 z.2.2)) := by
  rintro ⟨x,u,v⟩ ⟨y,s,t⟩ h
  obtain ⟨d,e⟩ := Prod.mk.inj h
  obtain ⟨f,g⟩ := headTail e
  exact Prod.ext f (Prod.ext d g)

theorem protocol {L : WordPair n → Word a × Word b} (d : Protocol a b L) :
    Budget (fun x y => L (x,y)) a b := by
  induction d with
  | stop =>
    exact (left (Y := Word n) (singleton _)).relax (Nat.zero_le _) (Nat.zero_le _)
  | @left a b send next _ ih =>
    have c := labels send (show Fintype.card (ZMod 2) ≤ 2^1 by rw [ZMod.card,pow_one])
    have v := (left (Y := Word n) c).thenRead
      (g := fun t x y => next t (x,y)) ih
    rw [Nat.add_comm 1,Nat.zero_add] at v
    exact v.relabel addLeft
  | @right a b send next _ ih =>
    have c := labels send (show Fintype.card (ZMod 2) ≤ 2^1 by rw [ZMod.card,pow_one])
    have v := (right (X := Word n) c).thenRead
      (g := fun t x y => next t (x,y)) ih
    rw [Nat.add_comm 1,Nat.zero_add] at v
    exact v.relabel addRight

theorem pull {X Y T U V : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
    {H : X → Y → T} (L : Budget H a b) (f : U → X) (g : V → Y) :
    Budget (fun x y => H (f x) (g y)) a b := by
  refine ⟨fun x y u v h => L.cross _ _ _ _ h,fun y => ?_,fun x => ?_⟩
  · refine (card_le_card ?_).trans (L.first (g y))
    intro z e
    obtain ⟨x,rfl⟩ := named.mp e
    exact named.mpr ⟨f x,rfl⟩
  refine (card_le_card ?_).trans (L.last (f x))
  intro z e
  obtain ⟨y,rfl⟩ := named.mp e
  exact named.mpr ⟨g y,rfl⟩

end Budget

end PolylogExtractors.SplitState

end

/-! ## The combined charge for both rejection tests -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

namespace Relay
open Trap
variable {T : Type} [Fintype T] {c n : ℕ}
  (w : B.Split) (H : p.State → p.State → T) (f g : T → Change p) (h : ℕ)

variable {H h}

omit [Fintype T] in
theorem cost_mark (L : Budget H c c) :
    Budget (mark H f g) (c+1) (c+1) := by
  refine L.thenRead (g := fun t x y => (decide (f t x = x),decide (g t y = y))) ?_
  exact fun _ => Budget.exchange (Budget.labels _ (by simp)) (Budget.labels _ (by simp))

omit [Fintype T] in
theorem cost_seed {h : ℕ} (L : Budget H c c) :
    Budget (seeded w H f g h) (c+1+(9*h+1)+4*p.e) (c+1+(9*h+1)+4*p.e) := by
  have l : Budget (step H f g h) (c+1+(9*h+1)) (c+1+(9*h+1)) :=
    send_budget (cost_mark f g L) _ _ _
  exact l.thenRead (g := fun r x y => w.exchange r.2 (f r.1.1 x) (g r.1.1 y))
    (fun r => (w.cost r.2).pull (f r.1.1) (g r.1.1))

omit [Fintype T] in
theorem cost_record (z : B.Primed h v n) (L : Budget H c c) :
    Budget (recorded w H f g h) (c+10*h) (c+10*h) := by
  have a := (cost_seed w f g (h := h) L).thenRead (g := sent w f g)
    (fun t => Budget.local_words
      (fun x => B.indexAt (w.combine t.2) (f t.1.1.1 x))
      (fun y => B.indexAt (w.combine t.2) (g t.1.1.1 y)))
  have b : c+1+(9*h+1)+4*p.e+p.r ≤ c+10*h := by
    have := z.depth
    have := z.prec
    have := z.narrow
    have := z.spare
    omega
  exact a.relax b b

omit [Fintype T] in
theorem cost_final (z : B.Primed h v n) (L : Budget H c c) :
    Budget (final w H f g h) (c+13*h) (c+13*h) := by
  have e : c+10*h+(2*h+1) ≤ c+13*h := by have := z.level; omega
  exact (send_budget (cost_record w f g z L) _ _ (2*h)).relax e e

end Relay
end Machine

end PolylogExtractors.SplitState

end

/-! ## The transmitted words recover both exact indices on every continuing leaf -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

namespace Relay
open Trap
variable {T : Type} [Fintype T] {c n : ℕ}
  (w : B.Split) (H : p.State → p.State → T) (f g : T → Change p) (h : ℕ)

@[expose] def same (t : Mark T) := t.2.1 = true ∧ t.2.2 = true
@[expose] def blocked (t : IndexPair T p) := Trap.empty t.1.1.2
@[expose] def force (t : Final T p) :=
  ¬same t.1.1.1.1 ∧ (blocked t.1 ∨ Trap.empty t.2)

@[expose] def trueReport (B : Machine p) (H : p.State → p.State → T)
    (f g : T → Change p) (x y : p.State) := B.response (f (H x y)) (g (H x y)) x y

@[expose] def fast (x y : p.State) : Report p.m :=
  if force (final w H f g h x y) then some none else trueReport B H f g x y

omit [Fintype T] in
theorem exact_seed (x y : p.State) (e : ¬Trap.empty (step H f g h x y).2) :
    w.combine (seeded w H f g h x y).2 = B.key (f (H x y) x) (g (H x y) y) := by
  apply w.exact_key (step H f g h x y).2 e
  · exact fun _ v => Heavy.got (P := label f (mark H f g x y))
      (μ := initial (p := p) (mark H f g) (mark H f g x y)) (x := x) (r := 9*h) v
  exact fun _ v => Heavy.got (P := label g (mark H f g x y))
    (μ := initial (p := p) (fun j i => mark H f g i j) (mark H f g x y))
    (x := y) (r := 9*h) v

omit [Fintype T] in
theorem exact_output (x y : p.State) (e : ¬blocked (recorded w H f g h x y)) :
    B.test (left B f (recorded w H f g h x y) x) (right B g (recorded w H f g h x y) y) =
      B.decode (f (H x y) x) (g (H x y) y) := by
  let X := f (H x y) x
  let Y := g (H x y) y
  change B.decodeAt (w.combine (seeded w H f g h x y).2) X Y = B.decode X Y
  rw [exact_seed w H f g h x y e]
  rfl

end Relay
end Machine

end PolylogExtractors.SplitState

end

/-! ## Local values held by one side as specified by the transcript -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
/-- The holder can vary across leaves, with the choice public from that leaf. -/
@[expose] def Held {X Y T U : Type} (H : X → Y → T) (F : X → Y → U) :=
  ∀ t, (∃ u : X → U, ∀ x y, H x y = t → F x y = u x) ∨
        ∃ u : Y → U, ∀ x y, H x y = t → F x y = u y

namespace Held
variable {X Y T U Z : Type} {H : X → Y → T} {F : X → Y → U}

theorem post (a : Held H F) (G : T → U → Z) :
    Held H (fun x y => G (H x y) (F x y)) := by
  intro t
  rcases a t with ⟨f,h⟩|⟨f,h⟩
  · exact Or.inl ⟨fun x => G t (f x),fun x y e => congrArg₂ G e (h x y e)⟩
  exact Or.inr ⟨fun y => G t (f y),fun x y e => congrArg₂ G e (h x y e)⟩

theorem tested (a : Held H F) (G : T → U → ℝ) (h : ∀ t, unitTest (G t)) :
    LeafTest H (fun x y => G (H x y) (F x y)) := by
  intro t
  rcases a t with ⟨f,g⟩|⟨f,g⟩
  · exact Or.inl ⟨fun x => G t (f x),fun _ => h _ _,fun x y e => congrArg₂ G e (g x y e)⟩
  exact Or.inr ⟨fun y => G t (f y),fun _ => h _ _,fun x y e => congrArg₂ G e (g x y e)⟩

end Held

namespace Machine.Trap
variable {p : Format} {T U : Type} {m : ℕ}

theorem one_holder (H : p.State → p.State → T) (P Q : T → p.State → Word m)
    (k : ℕ) (W : T → Word m → Word m → U) (u : T → U) :
    Held (send H P Q k) (fun x y =>
      if empty (send H P Q k x y).2 then u (H x y) else W (H x y) (P (H x y) x) (Q (H x y) y)) := by
  rintro ⟨t,a,b⟩
  cases a with
  | some z =>
    right
    refine ⟨fun y => W t z (Q t y),?_⟩
    intro x y e
    obtain ⟨l,r⟩ := Prod.mk.inj e
    have h : P (H x y) x = z := Heavy.got (Prod.mk.inj r).1
    subst t
    simp [e,empty,h]
  | none =>
    left
    cases b with
    | none =>
      refine ⟨fun _ => u t,?_⟩
      intro x y e
      have g : H x y = t := (Prod.mk.inj e).1
      simp [e,empty,g]
    | some z =>
      refine ⟨fun x => W t (P t x) z,?_⟩
      intro x y e
      obtain ⟨l,r⟩ := Prod.mk.inj e
      have h : Q (H x y) y = z := Heavy.got (Prod.mk.inj r).2
      subst t
      simp [e,empty,h]

end Machine.Trap

end PolylogExtractors.SplitState

end
