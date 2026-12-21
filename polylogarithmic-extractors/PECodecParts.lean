module

public import PECodecCatalog

public section
noncomputable section

/-! # Errors confined to two unflagged local labels -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

namespace Trap
open Budget Regular
variable {T : Type} [Fintype T] {c z : ℕ} {H : p.State → p.State → T}
    {P Q : T → p.State → Word m} {A : T → p.State → p.State → ℝ} {δ : ℝ}

/-- The independent estimate after restricting to any two sets carrying light labels. -/
@[expose] def Diffuse (P Q : T → p.State → Word m) (A : T → p.State → p.State → ℝ)
    (k : ℕ) (δ : ℝ) :=
  ∀ t μ ν, Source μ 0 → Source ν 0 → ∀ s u, Replace.Light μ s (P t) k →
    Replace.Light ν u (Q t) k →
    mean μ ν (fun x y => if x ∈ s ∧ y ∈ u then A t x y else 0) ≤ δ

@[expose] def light (H : p.State → p.State → T) (P : T → p.State → Word m)
    (z : ℕ) (t : T) := Heavy.rest (initial (p := p) H t) (P t) z

@[expose] def error (H : p.State → p.State → T) (P Q : T → p.State → Word m)
    (A : T → p.State → p.State → ℝ) (z : ℕ) (x y : p.State) : ℝ :=
  if x ∈ light H P z (H x y) ∧ y ∈ light (fun j i => H i j) Q z (H x y)
  then A (H x y) x y else 0

theorem independent_bound (L : Budget H c c) (a : Diffuse (p := p) P Q A k δ)
    (e : k ≤ z) : independent p (error H P Q A z) ≤ δ := by
  have g := Mean.dice_source p.State
  apply L.each g g
  intro t
  let J := fun y x => H x y
  refine ⟨fun x y => if x ∈ light H P z t ∧ y ∈ light J Q z t then A t x y else 0,?_,?_⟩
  · intro x y l
    rw [error,l]
  refine a t _ _ (inside_source g _) (inside_source g _) _ _ ?_ ?_
  · exact fun x hx => (Heavy.light _ _ _ _ hx).trans (Vary.cheaper e)
  exact fun y hy => (Heavy.light _ _ _ _ hy).trans (Vary.cheaper e)

end Trap
end Machine

end PolylogExtractors.SplitState

end

/-! ## Two changed blocks of small mass almost always reject -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

variable {c : ℕ}

theorem marginal_again {X Y Z : Type} [Fintype X] [Fintype Y]
    (w : X → ℝ) (f : X → Y) (g : Y → Z) :
    marginalLaw (marginalLaw w f) g = marginalLaw w (g ∘ f) := by
  funext z
  have e := Compression.moved w f (fun y => if g y = z then (1:ℝ) else 0)
  simpa only [marginalLaw,Function.comp_apply,mul_ite,mul_one,mul_zero] using e.symm

namespace Primed
variable (z : B.Primed h v c)
include z

theorem rare_blocks {s t : Finset p.State} (a : Source μ 0) (b : Source ν 0)
    {f g : Change p} (x : Replace.Light μ s (block (p := p) ∘ f) (7*h))
    (y : Replace.Light ν t (block (p := p) ∘ g) (7*h)) :
    mean μ ν (fun i j => if i ∈ s ∧ j ∈ t then B.success (f i) (g j) else 0) ≤
      20*(1/(2:ℝ)^v) := by
  refine (Mean.congr _ _ ?_).le.trans
    ((Mean.on_set μ ν s t (fun i j => B.success (f i) (g j))).le.trans ?_)
  · intro i j
    congr 1
  have n : 1/(2:ℝ)^h ≤ 20*(1/(2:ℝ)^v) :=
    (Vary.cheaper (by have := z.level; omega : v ≤ h)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  refine Mean.restricted a b s t (fun _ _ => B.success_le _ _) n ?_
  intro u w
  rw [Mean.move₂ _ _ f g B.success]
  have ax := Boxes.is_source a.1 (Budget.positive u)
  have by' := Boxes.is_source b.1 (Budget.positive w)
  refine z.reject (History.source_zero (Net.marg_pos ax.1 _) ((Net.marg_sum _ _).trans ax.2.1))
    (History.source_zero (Net.marg_pos by'.1 _) ((Net.marg_sum _ _).trans by'.2.1)) ?_ ?_
  · rw [entropy,marginal_again]
    exact Folded.label_source a u x (by omega)
  rw [entropy,marginal_again]
  exact Folded.label_source b w y (by omega)

end Primed
end Machine

end PolylogExtractors.SplitState

end

/-! ## Removing the overweight labels separately on each component -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

namespace Trap
open Budget Regular
variable {T : Type} [Fintype T] {c z : ℕ} {H : p.State → p.State → T}
    {P Q : T → p.State → Word m} {A : T → p.State → p.State → ℝ} {δ : ℝ}

@[expose] def keep (H : p.State → p.State → T) (P : T → p.State → Word m)
    (k z : ℕ) (μ : p.State → ℝ) (t : T) :=
  (light H P z t).filter fun x => P t x ∉ pool H P k μ t

omit [Fintype T] in
theorem kept : ∀ t : T, Replace.Light (inside μ (fibre H t))
    (keep H P k z μ t) (P t) k := by
  intro t x hx
  exact le_of_not_gt fun e =>
    (mem_filter.mp hx).2 (mem_filter.mpr ⟨mem_univ _,e⟩)

private theorem scalar {a : ℝ} (e : a ≤ 1) (u v b c : Prop)
    [Decidable u] [Decidable v] [Decidable b] [Decidable c] :
    (if u ∧ v then a else 0) - ((if u ∧ b then 1 else 0) + (if v ∧ c then 1 else 0)) ≤
      if (u ∧ ¬ b) ∧ (v ∧ ¬ c) then a else 0 := by
  by_cases w : u ∧ v
  · obtain ⟨h,g⟩ := w
    by_cases i : b <;> by_cases j : c <;> simp [h,g,i,j] <;> linarith
  have t : ¬((u ∧ ¬ b) ∧ (v ∧ ¬ c)) := fun r => w ⟨r.1.1,r.2.1⟩
  rw [ite_eq_right w,ite_eq_right t]
  exact sub_le_self _ (by split_ifs <;> norm_num)

omit [Fintype T] in
theorem trim (e : ∀ t i j, A t i j ≤ 1) (H : p.State → p.State → T)
    (P Q : T → p.State → Word m) (k z : ℕ) (μ ν : p.State → ℝ) (x y : p.State) :
    error H P Q A z x y - (fee H P k z μ x y + fee (fun j i => H i j) Q k z ν y x) ≤
      if x ∈ keep H P k z μ (H x y) ∧ y ∈ keep (fun j i => H i j) Q k z ν (H x y)
        then A (H x y) x y else 0 := by
  unfold error keep light fee
  simp only [mem_filter]
  exact scalar (e (H x y) x y) _ _ _ _

theorem trimmed_bound (L : Budget H c c) (a : Diffuse (p := p) P Q A k δ)
    (e : ∀ t i j, A t i j ≤ 1) (z : ℕ) (u : Source μ 0) (w : Source ν 0) :
    mean μ ν (fun x y => error H P Q A z x y -
      (fee H P k z μ x y + fee (fun j i => H i j) Q k z ν y x)) ≤ δ := by
  refine (Mean.mono u w (trim e H P Q k z μ ν)).trans ?_
  apply L.each u w
  intro t
  let J := fun y x => H x y
  refine ⟨fun x y => if x ∈ keep H P k z μ t ∧ y ∈ keep J Q k z ν t then A t x y else 0,?_,?_⟩
  · intro x y l
    rw [l]
  exact a t _ _ (inside_source u _) (inside_source w _) _ _ (kept t) (kept t)

end Trap
end Machine

end PolylogExtractors.SplitState

end

/-! ## Bounding both local fees on one component of the ideal law -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

namespace Trap
open Budget Regular
variable {T : Type} [Fintype T] {c z : ℕ} {H : p.State → p.State → T}
    {P Q : T → p.State → Word m} {A : T → p.State → p.State → ℝ} {δ : ℝ}

variable (d : B.Regular)

@[expose] def flag (H : p.State → p.State → T) (P : T → p.State → Word m)
    (k z : ℕ) (σ : p.Response → p.Response) :=
  test H P (catalog d H P k σ) z

theorem component (L : Budget H c c) (a : Diffuse (p := p) P Q A k δ)
    (e : ∀ t i j, A t i j ≤ 1) (z : ℕ) (u : Word p.m) (s : Word p.d) (t : Point p) :
    (avg fun w => avg fun r =>
      let x := d.sample s t w
      let y := d.sample s (rightPoint B u t) r
      error H P Q A z x y -
        (flag d H P k z (B.graph u).symm s x y +
          flag d (fun j i => H i j) Q k z (B.graph u) s y x)) ≤ δ := by
  have g := trimmed_bound L a e z (d.source s t) (d.source s (rightPoint B u t))
  unfold side at g
  rw [Mean.sample] at g
  refine (Avg.mono fun w => Avg.mono fun r => ?_).trans g
  refine sub_le_sub_left (add_le_add ?_ ?_) _
  · apply covered d H P k z (B.graph u).symm
    · exact d.index _ _ _ _ _
    change (B.graph u).symm (B.H t.1 (d.draw s t.2.1 t.1 (B.mate u t.2.2) r).1) = t.2.2
    rw [d.answer]
    exact (B.graph u).symm_apply_apply _
  apply covered d (fun j i => H i j) Q k z (B.graph u)
  · exact d.index _ _ _ _ _
  exact congrArg (B.graph u) (d.answer s t.1 t.2.1 t.2.2 w)

end Trap
end Machine

end PolylogExtractors.SplitState

end

/-! ## Charging the two hash tests in the message law -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

namespace Trap
open Budget Regular
variable {T : Type} [Fintype T] {c z : ℕ} {H : p.State → p.State → T}
    {P Q : T → p.State → Word m} {A : T → p.State → p.State → ℝ} {δ : ℝ}

variable (d : B.Regular)

theorem ideal_bound {n : ℕ} {ε : ℝ} (D : Views d n ε)
    (L : Budget H c c) (a : Diffuse (p := p) P Q A k δ) (e : ∀ t i j, A t i j ≤ 1)
    (budget : c+(z+1) ≤ n) (save : p.r+k+1+v ≤ z) (u : Word p.m) :
    d.probe u (fun _ => error H P Q A z) ≤ δ + (1/(2:ℝ)^v + ε) + (1/(2:ℝ)^v + ε) := by
  let F := flag d H P k z (B.graph u).symm
  let G := reverse (p := p) (flag d (fun j i => H i j) Q k z (B.graph u))
  have g : d.probe u (fun s x y => error H P Q A z x y - (F s x y + G s x y)) ≤ δ :=
    Avg.le fun s => Avg.le fun t => component d L a e z u s t
  rw [d.probe_sub,d.probe_add] at g
  have a₁ : d.probe u F ≤ 1/(2:ℝ)^v + ε :=
    left P _ D L (list_size d H P k (B.graph u).symm) save budget u
  have a₂ : d.probe u G ≤ 1/(2:ℝ)^v + ε :=
    right Q _ D L.turn (list_size d (fun j i => H i j) Q k (B.graph u)) save budget u
  rw [add_assoc]
  exact (sub_le_iff_le_add.mp g).trans (add_le_add le_rfl (add_le_add a₁ a₂))

end Trap
end Machine

end PolylogExtractors.SplitState

end

/-! ## A uniform estimate for the two discarded cases -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

namespace Trap
open Budget Regular
variable {T : Type} [Fintype T] {c z : ℕ} {H : p.State → p.State → T}
    {P Q : T → p.State → Word m} {A : T → p.State → p.State → ℝ} {δ : ℝ}

@[expose] def modest (d : B.Regular) (v : ℕ) (f : p.State → p.State → ℝ) :=
  ∀ u, d.probe u (fun _ => f) + independent p f ≤ 50*(1/(2:ℝ)^v)

variable {n : ℕ} (g : B.Primed h v n)
include g

theorem losses (L : Budget H c c) (a : Diffuse (p := p) P Q A k δ)
    (e : ∀ t i j, A t i j ≤ 1) (b : δ ≤ 20*(1/(2:ℝ)^v))
    (budget : c+(z+1) ≤ n+20*h) (save : p.r+k+1+v ≤ z) :
    modest g.regular v (error H P Q A z) := by
  intro u
  have h₁ := ideal_bound g.regular g.ready L a e budget save u
  have h₂ := independent_bound L a (show k ≤ z by omega)
  linarith only [h₁,h₂,b,Vary.cheaper g.fine]

theorem small_answers (L : Budget H c c) (P Q : T → p.State → p.Response)
    (e : c ≤ n+13*h) :
    modest g.regular v (error H P Q (fun t x y => B.pass (P t x) (Q t y)) (2*h)) := by
  have := g.spare
  have := g.depth
  have := g.prec
  refine losses g L (k := h+3*p.a) (δ := 4*(1/(2:ℝ)^p.a)) ?_
    (fun _ _ _ => B.pass_le _ _) ?_ (by omega) (by omega)
  · intro t μ ν a b s u x y
    have o := g.check.rare a b x y le_rfl
    refine (Mean.congr _ _ ?_).le.trans o
    intro i j
    congr 1
  exact mul_le_mul (by norm_num) (Vary.cheaper g.fine) (by positivity) (by norm_num)

theorem small_blocks (L : Budget H c c) (f q : T → Change p) (e : c ≤ n+h) :
    modest g.regular v (error H (fun t => block (p := p) ∘ f t)
      (fun t => block (p := p) ∘ q t) (fun t x y => B.success (f t x) (q t y)) (9*h)) := by
  have := g.spare
  have := g.depth
  have := g.prec
  refine losses g L (k := 7*h) ?_ (fun _ _ _ => B.success_le _ _) le_rfl (by omega) (by omega)
  exact fun _ _ _ a b _ _ x y => g.rare_blocks a b x y

end Trap
end Machine

end PolylogExtractors.SplitState

end

/-! ## The local words needed to evaluate a key -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

abbrev Input (p : Format) := Word (p.e+(p.e+p.e))
abbrev Parts (p : Format) := Input p × Word p.e × Word p.e

/-- The first word is determined by the two blocks. The remaining evaluations are local. -/
structure Split (B : Machine p) where
  value : Word p.q → Word p.q → Input p
  left : Input p → p.State → Word p.e
  right : Input p → p.State → Word p.e
  combine : Parts p → Word p.d
  equation : ∀ x y, let v := value (block (p := p) x) (block (p := p) y)
    combine (v, left v x, right v y) = B.key x y

end Machine

namespace Salt
open Tower
variable {j : ℕ} {p : Format}

@[expose] def unpack (c : p.e = deg j) (Z : Machine.Parts p) :=
  let d := triple c Z.1
  window p.d 0 ((word c).symm
    (d.2.1 + nz d.2.2 * (word c Z.2.1 + word c Z.2.2)))

@[expose] def decompose {A h v : ℕ} {a : JointCells.Kit A}
    (c : p.e = deg j) (G : Kit p) (b : Index.Valid a p h v) (Φ : Check p) :
    Machine.Split (build c G b Φ) where
  value := G
  left := fun w x => (word c).symm (lhs (line (p := p) c x) (nz (triple c w).1))
  right := fun w y => (word c).symm (rhs (line (p := p) c y) (nz (triple c w).1))
  combine := unpack (p := p) c
  equation := by
    intro x y
    change _ = shortKey (p := p) c G x y
    simp only [block,unpack,Equiv.apply_symm_apply,shortKey,whole,atDraw,from_parts]

end Salt

end PolylogExtractors.SplitState

end
