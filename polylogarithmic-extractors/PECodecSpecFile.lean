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

/-- Preserve the unchanged marker, reject blocked changes and otherwise publish the decoder
result. -/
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

/-- Successful decoding of the transformed pair when both transformed blocks are conditionally
light. -/
@[expose] def firstLoss (B : Machine p) (H : p.State → p.State → T)
    (f g : T → Change p) (h : ℕ) :=
  Trap.error (mark H f g) (label f) (label g) (fun t x y => B.success (f t.1 x) (g t.1 y)) (9*h)

/-- Acceptance indicator restricted to pairs with two conditionally light crossed responses. -/
@[expose] def lastLoss :=
  Trap.error (recorded w H f g h) (left B f) (right B g)
    (fun t x y => B.pass (left B f t x) (right B g t y)) (2*h)

/-- Indicator that forced rejection changes the report the decoder would have returned. -/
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

/-! ## Comparing the ideal and independent laws on changed transcript views -/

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

/-- Evaluate the transcript test with the simulated report after forced rejections. -/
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

/-- A function of the two n-bit shares with values in Y. -/
abbrev Table (n : ℕ) (Y : Type) := Word n → Word n → Y

/-- Obtain the marked decoder report using local changes selected by the transcript. -/
@[expose] def read (D : Decoder n m) (H : Table n T) (f : T → LocalMaps n)
    (x y : Word n) := report D (f (H x y)) (x,y)

/-- Expected table value under independent uniform shares. -/
@[expose] def ambient (F : Table n ℝ) := avg fun x => avg (F x)
/-- Expected table value on an encoding of z with a uniform random tape. -/
@[expose] def sample (E : Encoder n m t) (z : Word m) (F : Table n ℝ) :=
  avg fun u => F (E z u).1 (E z u).2

/-- Indicator that rejection is forced and the supplied report would change. -/
@[expose] def protest (force : Prop) (u : Report m) : ℝ :=
  if force ∧ u ≠ some none then 1 else 0
/-- Replace the supplied report by rejection when the specified condition holds. -/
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

/-- Evaluate the external transcript on the serialized internal states. -/
@[expose] def translated (x y : p.State) := H (l.state.symm x) (l.state.symm y)
/-- Transport the transcript-selected left change into the internal state representation. -/
@[expose] def first (i : T) (x : p.State) := l.state ((a i).1 (l.state.symm x))
/-- Transport the transcript-selected right change into the internal state representation. -/
@[expose] def second (i : T) (y : p.State) := l.state ((a i).2 (l.state.symm y))
/-- Remove auxiliary message bits while preserving rejection and the unchanged marker. -/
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

/-! # Recovering total variation from the one-sided event bounds -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Code
variable {n m t c h : ℕ} {δ : ℝ} {D : Decoder n m} {E : Encoder n m t}
    {T : Type} [Fintype T] {H : Word n → Word n → T}

/-- Every test value is either zero or one. -/
@[expose] def Binary (U : T → ℝ) := ∀ t, U t = 0 ∨ U t = 1

omit [Fintype T] in
theorem Binary.unit {U : T → ℝ} (u : Binary U) : unitTest U := by
  intro t
  rcases u t with e|e <;> rw [e] <;> norm_num

theorem distribution {p q : T → ℝ} (a : ∑ t, p t = 1) (b : ∑ t, q t = 1)
    (e : ∀ U : T → ℝ, Binary U → (∑ t, p t * U t) - (∑ t, q t * U t) ≤ δ) :
    tv p q ≤ δ := by
  let U (t : T) : ℝ := if q t ≤ p t then 1 else 0
  have h : Binary U := by
    intro t
    unfold U
    split <;> simp
  have hz : ∑ t, (p t - q t) = 0 := by rw [sum_sub_distrib,a,b,sub_self]
  rw [tv,← TV.positive hz]
  refine le_trans ?_ (e U h)
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t _ => ?_
  rw [← sub_mul,pos]
  unfold U
  split
  · next ht => rw [max_eq_left (sub_nonneg.mpr ht),mul_one]
  next ht => rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge ht)),mul_zero]

theorem tv_le {p q : T → ℝ} (a : ∑ t, p t = 1) (b : ∑ t, q t = 1)
    (e : ∀ U : T → ℝ, unitTest U → (∑ t, p t * U t) - (∑ t, q t * U t) ≤ δ) :
    tv p q ≤ δ :=
  distribution a b fun U h => e U h.unit

theorem ambient_sum (F : Table n ℝ) :
    (∑ s, independent n s * F s.1 s.2) = ambient F := by
  rw [Fintype.sum_prod_type]
  simp only [independent,mul_assoc,← mul_sum,Bit.fair_avg]
  rfl

theorem tv_view {R : WordPair n → T} (z : Word m)
    (e : ∀ U : T → ℝ, Binary U →
      let F := fun x y => U (R (x,y))
      sample E z F - ambient F ≤ δ) :
    tv (marginalLaw (fair t) (fun u => R (E z u)))
       (marginalLaw (independent n) R) ≤ δ := by
  have b : ∑ x, independent n x = 1 := by
    simpa only [mul_one,ambient,Avg.const] using ambient_sum (n := n) (fun _ _ => 1)
  refine distribution ((Net.marg_sum _ _).trans (Net.Board.fair_sum t))
    ((Net.marg_sum _ _).trans b) ?_
  intro U h
  rw [← Compression.moved,← Compression.moved,Bit.fair_avg]
  have g := ambient_sum (n := n) (fun x y => U (R (x,y)))
  simp only [Prod.mk.eta] at g
  rw [g]
  exact e U h

end Code

end PolylogExtractors.SplitState

end

/-! ## Field arithmetic for a prescribed key -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Salt
open Tower
variable {I : Type} {j N x : I → ℕ} {V : I → ℕ → ℕ}

/-- A uniform register program computes the binary encoding of the field element. -/
abbrev FieldProg (N : I → ℕ) (V : I → ℕ → ℕ) (f : (i : I) → K (j i)) :=
  Program N V (fun i => encoded (f i))

/-- Uniform programs for the evaluation point, offset and multiplier of a field draw. -/
structure DrawProg (N : I → ℕ) (V : I → ℕ → ℕ) (w : (i : I) → Draw (j i)) : Prop where
  c : FieldProg N V (fun i => (w i).1)
  r : FieldProg N V (fun i => (w i).2.1)
  f : FieldProg N V (fun i => (w i).2.2)

variable {L R : (i : I) → Piece (x i) (j i)} {w : (i : I) → Draw (j i)}
    {t : (i : I) → K (j i)} (d : Small N V (fun i => q (j i)))

include d

theorem nz_program (p : FieldProg N V t) : FieldProg N V (fun i => nz (t i)) := by
  refine (Program.branch p (Program.compact d) p).agree fun i => ?_
  have e : encoded (t i) = 0 ↔ t i = 0 := by
    constructor
    · intro h
      exact (Tower.bits _).injective (Place.inj (h.trans (by simp [number])))
    · intro h
      simp [h,encoded,number]
  simp only [e,nz]
  split <;> rfl

theorem eval_program (l : Small N V x)
    (X : Program N V (fun i => number (L i).1)) (A : FieldProg N V (fun i => (L i).2))
    (Y : Program N V (fun i => number (R i).1)) (B : FieldProg N V (fun i => (R i).2))
    (c : FieldProg N V t) :
    FieldProg N V (fun i => eval (L i) (R i) (t i)) :=
  Program.addK d.degree (Program.addK d.degree A (Program.mulK d B c))
    (Program.mulK d (Program.pointK d (l.add l) c (X.concat Y l)) (Program.powK d c (.const 2)))

theorem read_program (l : Small N V x)
    (X : Program N V (fun i => number (L i).1)) (A : FieldProg N V (fun i => (L i).2))
    (Y : Program N V (fun i => number (R i).1)) (B : FieldProg N V (fun i => (R i).2))
    (g : DrawProg N V w) : FieldProg N V (fun i => read (L i) (R i) (w i)) :=
  Program.addK d.degree g.r (Program.mulK d (nz_program d g.f)
    (eval_program (L := L) (R := R) d l X A Y B (nz_program d g.c)))

theorem undo_program {y : (i : I) → Word (x i)} (l : Small N V x)
    (X : Program N V (fun i => number (L i).1)) (A : FieldProg N V (fun i => (L i).2))
    (Y : Program N V (fun i => number (y i))) (g : DrawProg N V w) (u : FieldProg N V t) :
    FieldProg N V (fun i => undo (L i) (y i) (w i) (t i)) := by
  have c := nz_program d g.c
  have f := MultiShift.inverse_program d (nz_program d g.f)
  have t₁ := Program.mulK d f (Program.addK d.degree u g.r)
  have t₂ := Program.mulK d (Program.pointK d (l.add l) c (X.concat Y l))
    (Program.powK d c (.const 2))
  exact Program.mulK d (Program.addK d.degree (Program.addK d.degree t₁ A) t₂)
    (MultiShift.inverse_program d c)

end Salt

end PolylogExtractors.SplitState

end

/-! ## The local operations needed for the two uniform programs -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

variable {I : Type} {n : I → ℕ} {v : I → ℕ → ℕ} {p : I → Format}
  {B : (i : I) → Machine (p i)}

/-- A uniform register program computes the integer encoding of the word. -/
abbrev Has {d : I → ℕ} (n : I → ℕ) (v : I → ℕ → ℕ) (x : (i : I) → Word (d i)) :=
  Program n v (fun i => number (x i))

/-- Uniform computations of a state's data block, index block and pad. -/
structure HasState (n : I → ℕ) (v : I → ℕ → ℕ) {p : I → Format}
    (X : (i : I) → (p i).State) : Prop where
  front : Has n v (fun i => (X i).1.1)
  block : Has n v (fun i => (X i).1.2)
  pad : Has n v (fun i => (X i).2)

/-- Uniformly computable, polynomially bounded block, pad, key, message and tag lengths. -/
structure Sizes (n : I → ℕ) (v : I → ℕ → ℕ) (p : I → Format) : Prop where
  x : Small n v (fun i => (p i).x)
  q : Small n v (fun i => (p i).q)
  e : Small n v (fun i => (p i).e)
  d : Small n v (fun i => (p i).d)
  m : Small n v (fun i => (p i).m)
  a : Small n v (fun i => (p i).a)

theorem Sizes.M (s : Sizes n v p) : Small n v (fun i => (p i).M) := s.m.add s.a
theorem Sizes.N (s : Sizes n v p) : Small n v (fun i => (p i).n) := (s.x.add s.q).add s.e
theorem Sizes.L (s : Sizes n v p) : Small n v (fun i => (p i).length) :=
  s.N.add (s.q.add (s.e.add (s.x.sub s.M)))

/-- Uniform computations for indices, responses, first-block columns, tag checks, the short key
and right-pad inversion. -/
structure Gates (n : I → ℕ) (v : I → ℕ → ℕ) {p : I → Format}
    (B : (i : I) → Machine (p i)) : Prop extends Sizes n v p where
  short : ∀ {s : (i : I) → Word (p i).d} {u : (i : I) → Word (p i).q},
    Has n v s → Has n v u → Has n v (fun i => (B i).T (s i) (u i))
  long : ∀ {r : (i : I) → Word (p i).r} {x : (i : I) → Word (p i).x}
    {u : (i : I) → Word (p i).q},
    Has n v r → Has n v x → Has n v u → Has n v (fun i => (B i).H (r i) (x i,u i))
  columns : ∀ {r : (i : I) → Word (p i).r}, Has n v r →
    Has (fun z : Steps (fun i => (p i).x) => n z.1) (Program.indexed v (fun i => (p i).x))
      (fun z => (B z.1).onLeft (r z.1) (Echelon.axis z.2))
  check : ∀ {x y : (i : I) → Word (p i).m},
    Has n v x → Has n v y → Has n v (fun i => (B i).check (x i) (y i))
  key : ∀ {X Y : (i : I) → (p i).State},
    HasState n v X → HasState n v Y → Has n v (fun i => (B i).key (X i) (Y i))
  pad : ∀ {X : (i : I) → (p i).State} {y : (i : I) → Word (p i).x}
      {V : (i : I) → Word (p i).q} {t : (i : I) → Word (p i).e},
    HasState n v X → Has n v y → Has n v V → Has n v t →
      Has n v (fun i => (B i).peel (X i) (y i,V i) (t i))

end PolylogExtractors.SplitState

end

/-! ## Computing the check, the required response and its preimage -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

variable {I : Type} {n : I → ℕ} {v : I → ℕ → ℕ} {p : I → Format}
  {B : (i : I) → Machine (p i)}

namespace Gates
open Machine

theorem body_read (g : Gates n v B) {P : (i : I) → (p i).Response}
    (u : Has n v P) : Has n v (fun i => body (P i)) :=
  Program.extract u g.m (.const 0)

theorem tag_read (g : Gates n v B) {P : (i : I) → (p i).Response}
    (u : Has n v P) : Has n v (fun i => tag (P i)) :=
  Program.extract u g.a g.m

theorem mate_read (g : Gates n v B) {P : (i : I) → (p i).Response}
    {z : (i : I) → Word (p i).m} (e : Has n v z) (u : Has n v P) :
    Has n v (fun i => (B i).mate (z i) (P i)) := by
  have t := g.body_read u
  have d := Program.binarySum g.m t e
  exact d.concat (Program.binarySum g.a (g.tag_read u) (g.check t d)) g.m

theorem preimage (g : Gates n v B) {Q : (i : I) → (p i).Response}
    {r : (i : I) → Word (p i).r} {V : (i : I) → Word (p i).q}
    {f : (i : I) → Word ((p i).x-(p i).M)}
    (k : Has n v r) (u : Has n v V) (w : Has n v Q) (a : Has n v f) :
    Has n v (fun i => (B i).prescribe (r i) (V i) (Q i) (f i)) := by
  have z : Has n v (fun i => (0 : Word (p i).x)) :=
    (Program.const 0).agree fun _ => by simp [number]
  exact Solve.program_fill g.x g.M (fun i => (p i).head) (fun i => (B i).plain (r i))
    (g.columns k) (Program.binarySum g.M w (g.long k z u)) a

theorem placed (g : Gates n v B) {z : (i : I) → Word (p i).m}
    {X : (i : I) → (p i).State} {V : (i : I) → Word (p i).q}
    {t : (i : I) → Word (p i).e} {f : (i : I) → Word ((p i).x-(p i).M)}
    (e : Has n v z) (a : HasState n v X) (u : Has n v V) (b : Has n v t) (w : Has n v f) :
    HasState n v (fun i => (B i).place (z i) (X i) (V i) (t i) (f i)) := by
  have s := Program.extract b g.d (.const 0)
  have P := g.long (g.short s u) a.front a.block
  have y := g.preimage (g.short s a.block) u (g.mate_read e P) w
  exact ⟨y,u,g.pad a y u b⟩

end Gates

end PolylogExtractors.SplitState

end

/-! ## Decoding using the programs for the local operations -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

variable {I : Type} {n : I → ℕ} {v : I → ℕ → ℕ} {p : I → Format}
  {B : (i : I) → Machine (p i)}

namespace Gates
open Machine

theorem tested {a : Format} (D : Machine a) (P Q : a.Response) :
    (if number (tag P+tag Q) = number (D.check (body P) (body Q)) then
      number (body P+body Q)+1 else 0) = answer (D.test P Q) := by
  by_cases e : tag P+tag Q = D.check (body P) (body Q) <;> simp [test,e,Place.inj.eq_iff,answer]

theorem decode (g : Gates n v B) {X Y : (i : I) → (p i).State}
    (a : HasState n v X) (b : HasState n v Y) :
    Program n v (fun i => answer ((B i).decode (X i) (Y i))) := by
  have s := g.key a b
  have P := g.long (g.short s b.block) a.front a.block
  have Q := g.long (g.short s a.block) b.front b.block
  have u := g.body_read P
  have w := g.body_read Q
  have z := Program.binarySum g.m u w
  have d := Program.binarySum g.a (g.tag_read P) (g.tag_read Q)
  refine (d.chooseEQ (g.check u w) (z.add (.const 1)) (.const 0)).agree fun i => ?_
  exact tested (B i) _ _

theorem answer_code {a m : ℕ} (o : Option (Word m)) :
    answer (o.map (window a 0)) =
      if answer o = 0 then 0 else (answer o - 1) % 2^a + 1 := by
  cases o
  · rfl
  simp [answer,Window.as_word,Place.number_word]

theorem shorten (g : Gates n v B) {X Y : (i : I) → (p i).State}
    {m : I → ℕ} (a : HasState n v X) (b : HasState n v Y) (l : Small n v m) :
    Program n v (fun i => answer (((B i).decode (X i) (Y i)).map (window (m i) 0))) := by
  have z := g.decode a b
  exact (z.branch (.const 0) (((z.sub (.const 1)).mod l.shift).add (.const 1))).agree
    fun i => (answer_code _).symm

end Gates

end PolylogExtractors.SplitState

end

/-! ## Reading the fixed layout and the compressed tape -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

variable {I : Type} {n : I → ℕ} {v : I → ℕ → ℕ} {p : I → Format}
  {B : (i : I) → Machine (p i)}

namespace Sizes
variable {a b : I → ℕ}

theorem divide {u : (i : I) → Word (a i)} {w : (i : I) → Word (b i)}
    (z : Has n v (fun i => Fin.append (u i) (w i))) (l : Small n v a) (r : Small n v b) :
    Has n v u ∧ Has n v w :=
  ⟨(Program.extract z l (.const 0)).agree (fun _ => congrArg number (Lengths.appended _ _)),
    (Program.extract z r l).agree (fun _ => congrArg number (Readout.window_append_right _ _))⟩

theorem pieces {X : (i : I) → (p i).State} (s : Sizes n v p)
    (z : Has n v (fun i => (p i).stateBits (X i))) : HasState n v X := by
  obtain ⟨w,t⟩ := divide (u := fun i => (p i).coreBits (X i).1)
    (w := fun i => (X i).2) z (s.x.add s.q) s.e
  obtain ⟨x,y⟩ := divide (u := fun i => (X i).1.1) (w := fun i => (X i).1.2) w s.x s.q
  exact ⟨x,y,t⟩

theorem together {X : (i : I) → (p i).State} (s : Sizes n v p) (z : HasState n v X) :
    Has n v (fun i => (p i).stateBits (X i)) :=
  (Program.concat z.front z.block s.x).concat z.pad (s.x.add s.q)

theorem random {w : (i : I) → (p i).Tape} (s : Sizes n v p)
    (z : Has n v (fun i => (p i).tapeBits (w i))) :
    HasState n v (fun i => (w i).1) ∧ Has n v (fun i => (w i).2.1) ∧
    Has n v (fun i => (w i).2.2.1) ∧ Has n v (fun i => (w i).2.2.2) := by
  have l := s.x.sub s.M
  obtain ⟨a,b⟩ := divide (u := fun i => (p i).stateBits (w i).1)
    (w := fun i => Fin.append (w i).2.1 (Fin.append (w i).2.2.1 (w i).2.2.2))
      z s.N (s.q.add (s.e.add l))
  obtain ⟨c,d⟩ := divide b s.q (s.e.add l)
  exact ⟨s.pieces a,c,divide d s.e l⟩

end Sizes

end PolylogExtractors.SplitState

end

/-! ## Decoding and encoding the three field registers -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Salt
open Tower
variable {I : Type} {N j e : I → ℕ} {V : I → ℕ → ℕ}

theorem word_program (c : ∀ i, e i = deg (j i)) {x : (i : I) → Word (e i)}
    (t : Has N V x) : FieldProg N V (fun i => word (c i) (x i)) :=
  Program.toField (j := j) (w := fun i => Format.warp (c i) (x i))
    (Program.agree t fun i => (Strip.relabel_value (c i) (x i)).symm)

theorem print_program (c : ∀ i, e i = deg (j i)) {x : (i : I) → K (j i)}
    (t : FieldProg N V x) : Has N V (fun i => (word (c i)).symm (x i)) :=
  Program.agree t fun i => (Strip.relabel_value (c i).symm (bits _ (x i))).symm

theorem triple_program (c : ∀ i, e i = deg (j i)) (w : Small N V e)
    {x : (i : I) → Word (e i+(e i+e i))}
    (t : Has N V x) : DrawProg N V (fun i => triple (c i) (x i)) := by
  let y i := (Fin.appendEquiv (e i) (e i+e i)).symm (x i)
  let z i := (Fin.appendEquiv (e i) (e i)).symm (y i).2
  have h : Has N V (fun i => Fin.append (y i).1 (y i).2) :=
    Program.agree t fun i => congrArg number ((Fin.appendEquiv _ _).apply_symm_apply (x i)).symm
  obtain ⟨f,g⟩ := Sizes.divide h w (w.add w)
  have l : Has N V (fun i => Fin.append (z i).1 (z i).2) :=
    Program.agree g fun i => congrArg number ((Fin.appendEquiv _ _).apply_symm_apply (y i).2).symm
  obtain ⟨a,b⟩ := Sizes.divide l w w
  exact ⟨word_program c f,word_program c a,word_program c b⟩

end Salt

end PolylogExtractors.SplitState

end

/-! # The field read and its inverse in a common register environment -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Salt
open Tower
variable {I : Type} {N j h v : I → ℕ} {V : I → ℕ → ℕ} {p : I → Format}
    {G : (i : I) → Kit (p i)} {Φ : (i : I) → Check (p i)} {A : ℕ} {a : JointCells.Kit A}

/-- Polynomial size bounds and uniform computations for the field draw and tag check. -/
structure Circuit (N : I → ℕ) (V : I → ℕ → ℕ) {p : I → Format} (j : I → ℕ)
    (G : (i : I) → Kit (p i)) (Φ : (i : I) → Check (p i)) : Prop extends Sizes N V p where
  field : Small N V (fun i => Tower.q (j i))
  gen : ∀ {U W : (i : I) → Word (p i).q}, Has N V U → Has N V W →
    Has N V (fun i => G i (U i) (W i))
  tag : ∀ {u w : (i : I) → Word (p i).m}, Has N V u → Has N V w →
    Has N V (fun i => Φ i (u i) (w i))

namespace Circuit
variable (d : Circuit N V j G Φ) (c : ∀ i, (p i).e = deg (j i))
include d

theorem direct {X Y : (i : I) → (p i).State} (x : HasState N V X) (y : HasState N V Y) :
    Has N V (fun i => whole (p := p i) (c i) (G i) (X i) (Y i)) :=
  print_program c (read_program (L := fun i => line (p := p i) (c i) (X i))
    (R := fun i => line (p := p i) (c i) (Y i)) d.field d.x
    x.front (word_program c x.pad) y.front (word_program c y.pad)
    (triple_program c d.e (d.gen x.block y.block)))

theorem invert {X : (i : I) → (p i).State} {y : (i : I) → Word (p i).x}
    {W : (i : I) → Word (p i).q} {t : (i : I) → Word (p i).e}
    (x : HasState N V X) (u : Has N V y) (w : Has N V W) (z : Has N V t) :
    Has N V (fun i => peel (p := p i) (c i) (G i) (X i) (y i,W i) (t i)) :=
  print_program c (undo_program (L := fun i => line (p := p i) (c i) (X i))
    d.field d.x x.front (word_program c x.pad) u
    (triple_program c d.e (d.gen x.block w)) (word_program c z))

end Circuit
end Salt

end PolylogExtractors.SplitState

end

/-! ## Choosing a fallback projection by an exact rank test -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Index
variable {I : Type} {n m l N : I → ℕ} {v : I → ℕ → ℕ}
    {F : (i : I) → Word (n i) → Word (m i)}
    {x : (i : I) → Word (n i)}

theorem select (L : Small N v l) (M : Small N v m) (P : ∀ i, 0 < l i)
    (A : ∀ i u w, F i (u+w) = F i u + F i w)
    (C : Has (fun z : Steps l => N z.1) (Program.indexed v l)
       (fun z => F z.1 (window (n z.1) 0 (Echelon.axis z.2))))
    (X : Has N v x) (E : Has N v (fun i => F i (x i))) :
    Has N v (fun i =>
      (if Function.Surjective (F i ∘ window (n := l i) (n i) 0) then F i else window (m i) 0)
        (x i)) := by
  have t := Echelon.program_rank
    (L := fun i => F i ∘ window (n := l i) (n i) 0) L M P
    (fun i u w => by rw [Function.comp_apply, Window.add, A]; rfl) C
  refine (t.branch (Program.extract X M (.const 0)) E).agree fun i => ?_
  by_cases g : Function.Surjective (F i ∘ window (n := l i) (n i) 0) <;>
    simp [Program.truth,g]

theorem selected {s : I → ℕ} (L : Small N v l) (M : Small N v m) (P : ∀ i, 0 < l i)
    (H : (i : I) → Word (s i) → Word (n i) → Word (m i)) (r : (i : I) → Word (s i))
    (A : ∀ i u w, H i (r i) (u+w) = H i (r i) u + H i (r i) w)
    (C : Has (fun z : Steps l => N z.1) (Program.indexed v l)
       (fun z => H z.1 (r z.1) (window (n z.1) 0 (Echelon.axis z.2))))
    (X : Has N v x) (E : Has N v (fun i => H i (r i) (x i))) :
    Has N v (fun i => fix (l i) (H i) (r i) (x i)) := by
  refine (select (F := fun i => H i (r i)) L M P A C X E).agree fun i => ?_
  by_cases g : Function.Surjective (H i (r i) ∘ window (n := l i) (n i) 0) <;>
    simp [fix,Repair.replace,Repair.fills,g]

end Index

end PolylogExtractors.SplitState

end

/-! ## Running the two read algorithms on the input registers -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Index
open JointCells Readout
variable {A : ℕ} {a : Kit A} {I : Type} {p : I → Format} {N h v : I → ℕ}
  {V : I → ℕ → ℕ}

/-- Computable polynomial bounds including index width, entropy scale and precision. -/
structure Widths (N : I → ℕ) (V : I → ℕ → ℕ) (p : I → Format) (h v : I → ℕ) : Prop
    extends Sizes N V p where
  r : Small N V (fun i => (p i).r)
  block : Small N V h
  prec : Small N V v

namespace Widths
variable (w : Widths N V p h v) (b : ∀ i, Valid a (p i) (h i) (v i))
include w

theorem ix (l : I → ℕ) :
    Widths (fun z : Steps l => N z.1) (Program.indexed V l) (fun z => p z.1)
      (fun z => h z.1) (fun z => v z.1) :=
  ⟨⟨w.x.ix l,w.q.ix l,w.e.ix l,w.d.ix l,w.m.ix l,w.a.ix l⟩,
    w.r.ix l,w.block.ix l,w.prec.ix l⟩

theorem early {s : (i : I) → Word (p i).d} {x : (i : I) → Word (p i).q}
    (t : Has N V s) (u : Has N V x) : Has N V (fun i => (b i).early (s i) (x i)) :=
  a.early.call (i := fun i => (b i).shortRequest) w.q ((Small.const 3).mul w.block)
    (w.prec.add (.const 7)) w.r (z := s) (u := x) t u

theorem late {j : I → ℕ} (J : Small N V j) (l : ∀ i, j i ≤ (p i).M)
    {s : (i : I) → Word ((p i).r/2)} {x : (i : I) → Word ((p i).x+(p i).q)}
    (t : Has N V s) (u : Has N V x) : Has N V (fun i => (b i).late (j i) (l i) (s i) (x i)) :=
  (a.late.call (i := fun i => (b i).longRequest (j i) (l i)) (w.x.add w.q)
    (J.add ((Small.const 8).mul (w.prec.add (.const 7))))
    (w.prec.add (.const 7)) (z := s) (u := x) t u).extract J (.const 0)

end Widths
end Index

end PolylogExtractors.SplitState

end

/-! ## Evaluating the corrected short read and the uncorrected long read -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Index
open JointCells Readout
variable {A : ℕ} {a : Kit A} {I : Type} {p : I → Format} {N h v : I → ℕ}
  {V : I → ℕ → ℕ}

namespace Widths
variable (w : Widths N V p h v) (b : ∀ i, Valid a (p i) (h i) (v i))
include w

theorem short {s : (i : I) → Word (p i).d} {x : (i : I) → Word (p i).q}
    (t : Has N V s) (u : Has N V x) : Has N V (fun i => (b i).T (s i) (x i)) := by
  let q := fun i => (p i).q
  have g : ∀ i, 0 < q i := by
    intro i
    have := (b i).entropy
    have := (b i).wide
    dsimp [q]
    omega
  have y := Program.oneHot (w.q.ix q) (a := fun z => z.2) w.q.index
  apply selected w.q w.r g (fun i => (b i).early) s (fun i => (b i).early_ok.1 _) _
    u (w.early b t u)
  exact (w.ix q).early (fun z => b z.1) (Program.ix t q) (y.extract (w.q.ix q) (.const 0))

theorem raw {s : (i : I) → Word (p i).r}
    {x : (i : I) → Word ((p i).x+(p i).q)}
    (t : Has N V s) (u : Has N V x) : Has N V (fun i => (b i).raw (s i) (x i)) := by
  have R := w.r.div (.const 2)
  have key := Program.extract t (R.add R) (.const 0)
  have J := (Small.const 3).mul w.block
  have front := w.late b J (fun i => (b i).first) (key.extract R (.const 0)) u
  have back := w.late b (w.M.sub J) (fun _ => Nat.sub_le _ _) (key.extract R R) u
  exact ((Program.concat front back J).extract w.M (.const 0))

end Widths
end Index

end PolylogExtractors.SplitState

end

/-! ## Computing long answers and their columns with rank correction -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Index
open JointCells Readout
variable {A : ℕ} {a : Kit A} {I : Type} {p : I → Format} {N h v : I → ℕ}
  {V : I → ℕ → ℕ}

namespace Widths
variable (w : Widths N V p h v) (b : ∀ i, Valid a (p i) (h i) (v i))
include w

theorem corrected {s : (i : I) → Word (p i).r}
    {x : (i : I) → Word ((p i).x+(p i).q)}
    (t : Has N V s) (u : Has N V x) : Has N V (fun i => (b i).longRead (s i) (x i)) := by
  let l := fun i => (p i).x
  have y := Program.oneHot (w.x.ix l) (a := fun z => z.2) w.x.index
  apply selected w.x w.M (fun i => (p i).head) (fun i => (b i).raw) s
    (fun i => (b i).raw_ok.1 _) _ u (w.raw b t u)
  exact (w.ix l).raw (fun z => b z.1) (Program.ix t l)
    (y.extract ((w.x.add w.q).ix l) (.const 0))

theorem long {s : (i : I) → Word (p i).r} {x : (i : I) → Word (p i).x}
    {u : (i : I) → Word (p i).q} (t : Has N V s) (X : Has N V x) (U : Has N V u) :
    Has N V (fun i => (b i).H (s i) (x i,u i)) :=
  w.corrected b t (Program.concat X U w.x)

theorem columns {s : (i : I) → Word (p i).r} (t : Has N V s) :
    Has (fun z : Steps (fun i => (p i).x) => N z.1)
      (Program.indexed V (fun i => (p i).x))
      (fun z => (b z.1).H (s z.1) (Echelon.axis z.2,0)) := by
  let l := fun i => (p i).x
  have y := Program.oneHot (w.x.ix l) (a := fun z => z.2) w.x.index
  exact (w.ix l).long (fun z => b z.1) (Program.ix t l) y
    ((Program.const 0).agree fun _ => by simp [number])

end Widths
end Index

end PolylogExtractors.SplitState

end

/-! ## The numerical words in the layout -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Format
variable {p : Format} {n m f : ℕ} (u : n = p.n) (v : m+f = p.m)

theorem read_state (X : Word n) :
    number (p.stateBits ((p.layout u v).state X)) = number X := by
  change number (p.stateBits (p.stateBits.symm (warp u X))) = _
  rw [Equiv.apply_symm_apply]
  exact Strip.relabel_value u X

theorem print_state (X : p.State) :
    number ((p.layout u v).state.symm X) = number (p.stateBits X) :=
  Strip.relabel_value u.symm (p.stateBits X)

theorem read_front (a : Word m) (b : Word f) :
    number ((p.layout u v).message (a,b)) = number (Fin.append a b) :=
  Strip.relabel_value v (Fin.append a b)

theorem read_tape (w : Word (f+p.length)) :
    number (Fin.append ((p.layout u v).tape w).1
      (p.tapeBits ((p.layout u v).tape w).2)) = number w := by
  let e := (Fin.appendEquiv f p.length (α := ZMod 2))
  change number (Fin.append (e.symm w).1 (p.tapeBits (p.tapeBits.symm (e.symm w).2))) = _
  rw [Equiv.apply_symm_apply]
  exact congrArg number (e.apply_symm_apply w)

theorem first_message : (p.layout u v).recover = window m 0 := by
  funext x
  obtain ⟨⟨a,b⟩,rfl⟩ := (p.layout u v).message.surjective x
  rw [Layout.recover,Equiv.symm_apply_apply,Window.as_word,read_front]
  exact (Lengths.appended a b).symm.trans (Window.as_word (Fin.append a b) m 0)

end Format

end PolylogExtractors.SplitState

end

/-! ## Uniform programs for encoder and decoder from the local operations -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

variable {I : Type} {n : I → ℕ} {v : I → ℕ → ℕ} {p : I → Format}
  {B : (i : I) → Machine (p i)}

namespace Gates
variable {m f : I → ℕ}
  (u : ∀ i, n i = (p i).n) (w : ∀ i, m i + f i = (p i).m)
  (g : Gates n v B)
include u w g

theorem read {X : (i : I) → Word (n i)} (x : Has n v X) :
    HasState n v (fun i => ((p i).layout (u i) (w i)).state (X i)) :=
  g.toSizes.pieces (Program.agree x fun i => (Format.read_state (u i) (w i) (X i)).symm)

theorem decoder {X Y : (i : I) → Word (n i)}
    (x : Has n v X) (y : Has n v Y) (l : Small n v m) :
    Program n v (fun i => answer (((p i).layout (u i) (w i)).decode (B i) (X i,Y i))) := by
  refine (g.shorten (read u w g x) (read u w g y) l).agree fun i => ?_
  rw [Layout.decode,Format.first_message]

theorem encoder {z : (i : I) → Word (m i)} {r : (i : I) → Word (f i+(p i).length)}
    (a : Has n v z) (b : Has n v r) (l : Small n v m) (t : Small n v f) :
    Program n v (fun i => pack (((p i).layout (u i) (w i)).encode (B i) (z i) (r i))) := by
  let L i := (p i).layout (u i) (w i)
  let R i := (L i).tape (r i)
  have d : Has n v (fun i => Fin.append (R i).1 ((p i).tapeBits (R i).2)) :=
    Program.agree b fun i => (Format.read_tape (u i) (w i) (r i)).symm
  obtain ⟨j,k⟩ := Sizes.divide d t g.L
  have hz : Has n v (fun i => (L i).message (z i,(R i).1)) :=
    (Program.concat a j l).agree fun i => (Format.read_front (u i) (w i) (z i) (R i).1).symm
  obtain ⟨x,y,h,e⟩ := g.toSizes.random k
  have P := g.toSizes.together x
  have Q := g.toSizes.together (g.placed hz x y h e)
  refine (Program.add P (g.N.shift.mul Q)).agree fun i => ?_
  simp only [pack,Layout.encode,Machine.make,Format.print_state,u i]
  rfl

end Gates

end PolylogExtractors.SplitState

end

/-! ## All local programs from the supplied pair map and check -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Salt
open Tower
variable {I : Type} {N j h v : I → ℕ} {V : I → ℕ → ℕ} {p : I → Format}
    {G : (i : I) → Kit (p i)} {Φ : (i : I) → Check (p i)} {A : ℕ} {a : JointCells.Kit A}

theorem gates (w : Index.Widths N V p h v) (d : Circuit N V j G Φ)
    (c : ∀ i, (p i).e = deg (j i)) (b : ∀ i, Index.Valid a (p i) (h i) (v i)) :
    Gates N V (fun i => build (c i) (G i) (b i) (Φ i)) where
  toSizes := w.toSizes
  short := w.short b
  long := w.long b
  columns := w.columns b
  check := d.tag
  key x y := Program.extract (d.direct c x y) w.d (.const 0)
  pad := d.invert c

end Salt

end PolylogExtractors.SplitState

end

/-! ## The size calculations used by both code programs -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Spec
open JointCells
variable {I : Type} {N : I → ℕ} {V : I → ℕ → ℕ} {p : I → Params}
    {A : ℕ} {kit : Kit A}

/-- Computable, polynomially bounded share, payload, communication and error parameters. -/
structure File (N : I → ℕ) (V : I → ℕ → ℕ) (p : I → Params) : Prop where
  n : Small N V (fun i => (p i).n)
  payload : Small N V (fun i => (p i).m)
  send : Small N V (fun i => (p i).ℓ)
  error : Small N V (fun i => (p i).b)

namespace File
variable (z : File N V p) (w : ∀ i, Room A (cost kit) (p i))
include z

theorem width : Small N V (fun i => h (p i)) :=
  (z.n.sub (z.payload.add z.send)).div (.const 100)

theorem prec : Small N V (fun i => v (p i)) :=
  z.error.add z.n.scale

theorem short : Small N V (fun i => d (p i)) :=
  (Small.const (2^150)).mul (z.prec.add (.const 7))

theorem tag : Small N V (fun i => a (p i)) := (Small.const 8).mul z.short

theorem field : Small N V (fun i => Tower.q (j (p i))) := z.tag.qLevel

theorem block : Small N V (fun i => q (p i)) := z.send.add ((Small.const 24).mul z.width)

theorem all : Index.Widths N V (fun i => format (w i)) (fun i => h (p i)) (fun i => v (p i)) :=
  ⟨⟨z.n.sub (z.block.add z.field.degree),z.block,z.field.degree,z.short,
    z.payload.add ((Small.const 4).mul z.width),z.tag⟩,
    (Small.const 2).mul (((Small.const kit.C).mul (z.prec.add (.const 7))).mul
      (ratio_program (z.prec.add (.const 7)) z.n)),z.width,z.prec⟩

theorem tapes : Small N V (fun i => 4*h (p i)+(format (w i)).length) :=
  ((Small.const 4).mul z.width).add (z.all w).L

end File
end Spec

end PolylogExtractors.SplitState

end
