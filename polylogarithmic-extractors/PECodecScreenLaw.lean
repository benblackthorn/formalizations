module

public import PECodecHolders

public section
noncomputable section

/-! # The modified report is determined by one publicly specified holder -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

namespace Relay
open Trap
variable {T : Type} [Fintype T] {c n : ℕ}
  (w : B.Split) (H : p.State → p.State → T) (f g : T → Change p) (h : ℕ)

@[expose] def publish (t : IndexPair T p) (v : Option (Word p.m)) : Report p.m :=
  if same t.1.1.1 then none else if blocked t then some none else some v

omit [Fintype T] in
theorem true_eq (x y : p.State) :
    trueReport B H f g x y =
      if same (recorded w H f g h x y).1.1.1 then none else some
        (B.decode (f (H x y) x) (g (H x y) y)) := by
  change _ = if same (mark H f g x y) then _ else _
  simp only [trueReport,response,same,mark,decide_eq_true_eq]

omit [Fintype T] in
theorem fast_eq (x y : p.State) :
    let i := recorded w H f g h x y
    fast w H f g h x y =
      if Trap.empty (final w H f g h x y).2 then publish i none
      else publish i (B.test (left B f i x) (right B g i y)) := by
  let i := recorded w H f g h x y
  have e : force (final w H f g h x y) ↔
      ¬same i.1.1.1 ∧ (blocked i ∨ Trap.empty (final w H f g h x y).2) := Iff.rfl
  simp only [fast, e, true_eq w H f g h, publish]
  by_cases a : same i.1.1.1
  · simp [i] at a
    simp [i,a]
  by_cases b : blocked i
  · simp [i] at a b
    simp [i,a,b]
  have u := exact_output w H f g h x y b
  simp [i] at a b
  simp [i,a,b,u]

omit [Fintype T] in
theorem holder : Held (final w H f g h) (fast w H f g h) := by
  rw [show fast w H f g h = _ from funext fun x => funext fun y => fast_eq w H f g h x y]
  exact one_holder (recorded w H f g h) (left B f) (right B g) (2*h)
    (fun i x y => publish i (B.test x y)) (fun i => publish i none)

end Relay
end Machine

end PolylogExtractors.SplitState

end

/-! ## Every discrepancy is charged to a successful decoding skipped by one test -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

namespace Relay
open Trap
variable {T : Type} [Fintype T] {c n : ℕ}
  (w : B.Split) (H : p.State → p.State → T) (f g : T → Change p) (h : ℕ)

@[expose] def firstLoss (B : Machine p) (H : p.State → p.State → T)
    (f g : T → Change p) (h : ℕ) :=
  Trap.error (mark H f g) (label f) (label g) (fun t x y => B.success (f t.1 x) (g t.1 y)) (9*h)

@[expose] def lastLoss :=
  Trap.error (recorded w H f g h) (left B f) (right B g)
    (fun t x y => B.pass (left B f t x) (right B g t y)) (2*h)

@[expose] def missed (x y : p.State) : ℝ :=
  if force (final w H f g h x y) ∧ trueReport B H f g x y ≠ some none then 1 else 0

omit [Fintype T] in
theorem charged (x y : p.State) :
    missed w H f g h x y ≤ firstLoss B H f g h x y + lastLoss w H f g h x y := by
  let t := recorded w H f g h x y
  let X := f (H x y) x
  let Y := g (H x y) y
  rw [firstLoss,lastLoss,Trap.error_eq,Trap.error_eq]
  change _ ≤ (if blocked t then B.success X Y else 0) +
     (if Trap.empty (final w H f g h x y).2 then B.pass (left B f t x) (right B g t y) else 0)
  rw [missed]
  split
  · next e =>
    have k : ¬same t.1.1.1 := e.1.1
    have d : B.decode X Y ≠ none := by
      intro a
      apply e.2
      rw [true_eq w H f g h,ite_eq_right k]
      exact congrArg some a
    by_cases b : blocked t
    · have u : B.success X Y = 1 := ite_eq_right d
      rw [ite_eq_left b,u]
      exact le_add_of_nonneg_right (by split; exact B.pass_nonneg _ _; exact le_rfl)
    have a : Trap.empty (final w H f g h x y).2 := e.1.2.resolve_left b
    have v : B.test (left B f t x) (right B g t y) ≠ none :=
      (exact_output w H f g h x y b).trans_ne d
    rw [ite_eq_right b,ite_eq_left a,pass,ite_eq_right v,zero_add]
  exact add_nonneg (by split; exact B.success_nonneg _ _; exact le_rfl)
    (by split; exact B.pass_nonneg _ _; exact le_rfl)

end Relay
end Machine

end PolylogExtractors.SplitState

end

/-! ## The total approximation cost for the two state laws -/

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

theorem total (a : B.Primed h v n) (L : Budget H c c) (b : c ≤ n) (u : Word p.m) :
    a.regular.probe u (fun _ => missed w H f g h) + independent p (missed w H f g h) ≤
      100*(1/(2:ℝ)^v) := by
  have t₁ : Trap.modest a.regular v (firstLoss B H f g h) :=
    Trap.small_blocks a (cost_mark f g L) (fun t => f t.1) (fun t => g t.1)
      (by have := a.level; omega)
  have t₂ : Trap.modest a.regular v (lastLoss w H f g h) :=
    Trap.small_answers a (cost_record w f g a L) _ _ (by omega)
  have e := Mean.dice_source p.State
  refine (add_le_add (a.regular.probe_mono u (fun _ => charged w H f g h))
    (Mean.mono e e (charged w H f g h))).trans ?_
  rw [a.regular.probe_add,Mean.add]
  linarith only [t₁ u,t₂ u]

omit [Fintype T] in
theorem good (x y : p.State) : 0 ≤ missed w H f g h x y := by
  rw [missed]
  split <;> norm_num

omit [Fintype T] in
theorem difference (U : Report p.m → ℝ) (e : unitTest U) (x y : p.State) :
    |U (trueReport B H f g x y) - U (fast w H f g h x y)| ≤ missed w H f g h x y := by
  by_cases b : force (final w H f g h x y)
  · by_cases q : trueReport B H f g x y = some none
    · simp [fast,missed,b,q]
    rw [fast,missed,ite_eq_left b,ite_eq_left (And.intro b q)]
    exact abs_sub_le_iff.mpr
      ⟨(sub_le_self _ (e _).1).trans (e _).2,(sub_le_self _ (e _).1).trans (e _).2⟩
  simp [fast,missed,b]

end Relay
end Machine

end PolylogExtractors.SplitState

end

/-! ## The ideal law and the independent law agree on changed transcript views -/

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

@[expose] def after (w : B.Split) (H : p.State → p.State → T) (f g : T → Change p) (h : ℕ)
    (U : T → Report p.m → ℝ) (x y : p.State) := U (H x y) (fast w H f g h x y)

omit [Fintype T] in
theorem observed (U : T → Report p.m → ℝ) (a : ∀ t, unitTest (U t)) :
    Local (p := p) (final w H f g h) (fun _ => after w H f g h U) := by
  intro t
  have e := (holder w H f g h).tested (fun q => U q.1.1.1.1.1) (fun _ => a _) t
  rcases e with ⟨u,x,y⟩|⟨u,x,y⟩
  · exact .inl ⟨fun _ => u,fun _ => x,fun _ _ g _ => y _ _ g⟩
  exact .inr ⟨fun _ => u,fun _ => x,fun _ _ g _ => y _ _ g⟩

include w in
theorem difference_bound (z : B.Primed h v n) (L : Budget H c c) (b : c ≤ n)
    (U : T → Report p.m → ℝ) (a : ∀ t, unitTest (U t)) (u : Word p.m) :
    z.regular.probe u (fun _ => B.watch H f g U) - independent p (B.watch H f g U) ≤
      104*(1/(2:ℝ)^v) := by
  have v₀ := z.ready ((cost_final w f g z L).relax (show c+13*h ≤ n+20*h by omega)
    (by omega)) (observed w f g U a) u
  rw [baseProbe,Avg.const] at v₀
  have v₁ : z.regular.probe u (fun _ x y => B.watch H f g U x y - after w H f g h U x y) ≤
      z.regular.probe u (fun _ => missed w H f g h) :=
    z.regular.probe_mono u fun _ x y =>
      (abs_le.mp (difference w f g (H := H) (h := h) _ (a (H x y)) x y)).2
  rw [z.regular.probe_sub] at v₁
  have d := Mean.dice_source p.State
  have v₂ : independent p (fun x y => after w H f g h U x y - B.watch H f g U x y) ≤
      independent p (missed w H f g h) := by
    apply Mean.mono d d
    intro x y
    exact (abs_sub_le_iff.mp (difference w f g (H := H) (h := h) _ (a (H x y)) x y)).2
  change mean _ _ _ ≤ _ at v₂
  rw [Mean.sub] at v₂
  linarith only [v₁,v₂,(le_abs_self _).trans v₀,Vary.cheaper z.fine,total w f g z L b u]

end Relay
end Machine

end PolylogExtractors.SplitState

end

/-! ## Comparison on a fixed extended message and every rectangular transcript -/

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

include w in
theorem compare (z : B.Primed h v n) (L : Budget H c c) (b : c ≤ n)
    (U : T → Report p.m → ℝ) (a : ∀ t, unitTest (U t)) (u : Word p.m) :
    (avg fun t => B.watch H f g U (B.make u t).1 (B.make u t).2) -
      independent p (B.watch H f g U) ≤ 105*(1/(2:ℝ)^v) := by
  have e : 3*h+(2*h+1+p.a)+(c+p.r+p.a) ≤ p.q-p.r := by
    have := z.depth
    have := z.prec
    have := z.spare
    have := z.room
    omega
  have f₁ := z.regular.watch_gap z.check z.key z.deep e z.prec L f g U a u
  have f₂ := difference_bound w f g z L b U a u
  unfold Regular.probe at f₂
  linarith only [f₁,f₂]

theorem independent_error (z : B.Primed h v n) (L : Budget H c c) (b : c ≤ n) :
    independent p (missed w H f g h) ≤ 100*(1/(2:ℝ)^v) := by
  have e : 0 ≤ z.regular.probe 0 (fun _ => missed w H f g h) :=
    Avg.nonneg fun _ => Avg.nonneg fun _ => Avg.nonneg fun _ =>
      Avg.nonneg fun _ => good w f g _ _
  exact (le_add_of_nonneg_left e).trans (total w f g z L b 0)

end Relay
end Machine

end PolylogExtractors.SplitState

end

/-! ## Two guarantees for a code, used also for several requests -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Code
variable {n m t c h : ℕ} {δ : ℝ} {D : Decoder n m} {E : Encoder n m t}
    {T : Type} [Fintype T] {H : Word n → Word n → T}

abbrev Table (n : ℕ) (Y : Type) := Word n → Word n → Y

@[expose] def read (D : Decoder n m) (H : Table n T) (f : T → LocalMaps n)
    (x y : Word n) := report D (f (H x y)) (x,y)

@[expose] def ambient (F : Table n ℝ) := avg fun x => avg (F x)
@[expose] def sample (E : Encoder n m t) (z : Word m) (F : Table n ℝ) :=
  avg fun u => F (E z u).1 (E z u).2

@[expose] def protest (force : Prop) (u : Report m) : ℝ :=
  if force ∧ u ≠ some none then 1 else 0
@[expose] def rewrite (force : Prop) (u : Report m) : Report m :=
  if force then some none else u

/-- A transcript plus one changed report may be tested on every message. -/
@[expose] def Screen (E : Encoder n m t) (D : Decoder n m) (c : ℕ) (δ : ℝ) :=
  ∀ {T : Type} [Fintype T] {H : Table n T}, Budget H c c → ∀ (f : T → LocalMaps n)
    (U : T → Report m → ℝ), (∀ t, unitTest (U t)) → ∀ z,
      let F := fun x y => U (H x y) (read D H f x y)
      sample E z F - ambient F ≤ δ

/-- Extra local exchanges recover a report from one specified holder.
The extended transcript says when to force rejection. -/
@[expose] def Simulate (D : Decoder n m) (c h : ℕ) (δ : ℝ) :=
  ∀ {T : Type} [Fintype T] {H : Table n T} {r : ℕ}, Budget H r r → r ≤ c →
    ∀ (f : T → LocalMaps n), ∃ (I : Type) (_ : Fintype I) (J : Table n I)
      (prev : I → T) (skip : I → Prop),
      Budget J (r+13*h) (r+13*h) ∧ (∀ x y, prev (J x y) = H x y) ∧
      Held J (fun x y => rewrite (skip (J x y)) (read D H f x y)) ∧
      ambient (fun x y => protest (skip (J x y)) (read D H f x y)) ≤ δ

end Code

end PolylogExtractors.SplitState

end

/-! ## Transport of local changes and of the marker through the bit layouts -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Layout
open Code
variable {p : Format} {n m f t c h v : ℕ} {B : Machine p}
    (l : Layout p n m f t) {T : Type} [Fintype T] (H : Table n T) (a : T → LocalMaps n)

@[expose] def translated (x y : p.State) := H (l.state.symm x) (l.state.symm y)
@[expose] def first (i : T) (x : p.State) := l.state ((a i).1 (l.state.symm x))
@[expose] def second (i : T) (y : p.State) := l.state ((a i).2 (l.state.symm y))
@[expose] def lower (u : Report p.m) : Report m := u.map (Option.map l.recover)

omit [Fintype T] in
theorem response_eq (B : Machine p) (x y : p.State) :
    l.lower (Machine.Relay.trueReport B (l.translated H) (l.first a) (l.second a) x y) =
      Code.read (l.decode B) H a (l.state.symm x) (l.state.symm y) := by
  have w (u : Word n) (x : p.State) : l.state u = x ↔ u = l.state.symm x :=
    l.state.eq_symm_apply.symm
  simp only [Machine.Relay.trueReport,Machine.response,first,second,translated,lower,
    Code.read,report,Prod.mk.injEq,w,decode]
  split <;> rfl

omit [Fintype T] in
theorem original_eq (B : Machine p) (x y : Word n) :
    Code.read (l.decode B) H a x y =
      l.lower (Machine.Relay.trueReport B (l.translated H) (l.first a) (l.second a)
        (l.state x) (l.state y)) := by
  rw [response_eq,Equiv.symm_apply_apply,Equiv.symm_apply_apply]

theorem ambient_eq (F : Table n ℝ) :
    ambient F = Machine.independent p (fun x y => F (l.state.symm x) (l.state.symm y)) := by
  rw [Machine.independent,Mean.uniform]
  refine (Avg.reindex l.state.symm (fun x => avg (F x))).symm.trans (Avg.cong fun x => ?_)
  exact (Avg.reindex l.state.symm (F (l.state.symm x))).symm

end Layout

end PolylogExtractors.SplitState

end

/-! ## Comparison after hiding the extra message coordinates -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Layout
open Code
variable {p : Format} {n m f t c h v : ℕ} {B : Machine p}
    (l : Layout p n m f t) {T : Type} [Fintype T] (H : Table n T) (a : T → LocalMaps n)

theorem averaged (B : Machine p) (F : Table n ℝ) (z : Word m) :
    sample (l.encode B) z F =
      avg fun r => avg fun t =>
        F (l.state.symm (B.make (l.message (z,r)) t).1)
          (l.state.symm (B.make (l.message (z,r)) t).2) := by
  let G (u : Word f × p.Tape) := F (l.state.symm (B.make (l.message (z,u.1)) u.2).1)
      (l.state.symm (B.make (l.message (z,u.1)) u.2).2)
  exact (Avg.reindex l.tape G).trans (Avg.product G)

theorem transfer (B : Machine p) (F : Table n ℝ) (G : p.State → p.State → ℝ) {δ : ℝ}
    (e : ∀ x y, F (l.state.symm x) (l.state.symm y) = G x y)
    (h : ∀ u, (avg fun t => G (B.make u t).1 (B.make u t).2) - Machine.independent p G ≤ δ)
    (z : Word m) :
    sample (l.encode B) z F - ambient F ≤ δ := by
  rw [averaged,l.ambient_eq]
  simp_rw [e]
  rw [← Avg.const (X := Word f) (Machine.independent p G),← Avg.sub]
  exact Avg.le fun r => h (l.message (z,r))

theorem screen (w : B.Split) (e : B.Primed h v c) :
    Screen (l.encode B) (l.decode B) c (105*(1/(2:ℝ)^v)) := by
  intro T _ H L a U u z
  dsimp only
  have b : Budget (l.translated H) c c := L.pull l.state.symm l.state.symm
  let A := fun i r => U i (l.lower r)
  have h₁ : ∀ i, unitTest (A i) := fun _ _ => u _ _
  let W := B.watch (l.translated H) (l.first a) (l.second a) A
  refine l.transfer B _ W ?_ (Machine.Relay.compare w (l.first a) (l.second a) e b le_rfl A h₁) z
  intro x y
  exact congrArg (U (H (l.state.symm x) (l.state.symm y))) (l.response_eq H a B x y).symm

end Layout

end PolylogExtractors.SplitState

end
