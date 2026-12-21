module

public import PEExpandedBudget

public section
noncomputable section

/-! # Numerical requirements for a rational sum scheme -/

section

namespace PolylogExtractors.Expanded
open Classical Finset JointCells PolylogExtractors.Dense

open JointChanges (Plan Scheme)

abbrev count (D t : ℕ) := 2*(t+1)*Poles.limit D + 1

abbrev spec (v : ListCase) (C : ℕ) : Plan := JointChanges.basis v C

structure Layout (γ : ℝ) (R G D H : ℕ) (p : Plan) : Prop where
  setup : p.Setup
  rank : p.ρ ≤ p.n
  reader : H*(p.u+3)*readRatio (p.u+3) (p.m-3*p.u) ≤ p.d
  seed : Budget p R G D (count D p.t) (target p.n G)
  parts : ∀ k : ℕ, (1/2+γ)*p.n ≤ k → width γ p.n + (target p.n G + (p.a₀+1)) ≤ k
  short : p.m/4 ≤ target p.n G
  space : p.m + target p.n G ≤ p.n

namespace Layout

variable {γ : ℝ} {R G D H : ℕ} {p : Plan} (b : Layout γ R G D H p) (h : LongRead H)
open JointChanges.Plan Disclosure

theorem dim (b : Layout γ R G D H p) : 1 ≤ p.n ∧ p.k ≤ p.n :=
  ⟨b.setup.dim.trans (dims _ _).1,b.setup.cap.trans (dims _ _).1⟩

@[expose] def long : LongRequest :=
  ⟨⟨p.n,p.m-3*p.u,p.u+3,b.dim.1,by have := b.dim; have := b.setup.valid_m; omega,by omega⟩,
    by change scale p.n ≤ p.u+3; unfold Plan.u Plan.B; omega,
    by
      have := b.setup.ordered
      have := b.setup.width
      change 8*(p.u+3) ≤ p.m-3*p.u
      have := b.setup.sizes
      omega⟩

@[expose] def initial (a : Bool) (s : Word p.d) (x : Word p.n) : Word (p.m+a.toNat-p.d) :=
  window _ 0 (h.padded b.long p.d s x)

theorem initial_ok (a : Bool) :
    Strong (b.initial h a) (p.m-3*p.u) (p.u+3) := by
  have j := h.padded_law (i:=b.long) (d:=p.d) b.reader
  refine ⟨fun s x y => ?_,Readout.prefix_sound j.2 ?_⟩
  · exact (congrArg (window (p.m+a.toNat-p.d) 0) (j.1 s x y)).trans (Window.add _ _ _ _)
  change p.m+a.toNat-p.d ≤ p.m-3*p.u-8*(p.u+3)
  have := b.setup.width
  have := Bool.toNat_le a
  have := p.basic
  unfold Plan.u at *
  omega

@[expose] def make (a : Bool) : Scheme p a :=
  ⟨Dense.Seed.many R p.e D (count D p.t),
    Repair.replace id id (fallback .sum p.n (p.m+a.toNat-p.d)) (b.initial h a)⟩

theorem strong (a : Bool) : Strong (b.make h a).H (p.m-3*p.u) p.u :=
  Repair.changed_strength (b.initial_ok h a) Function.injective_id Function.injective_id
    (fun _ _ => rfl) (fun _ _ => rfl) (fallback_add .sum _ _)
    (by have := b.dim; have := b.setup.valid_m; omega)

theorem onto (a : Bool) (s : Word p.d) : Function.Surjective ((b.make h a).H s) := by
  have l : p.m+a.toNat-p.d ≤ p.n := by
    have := b.setup.valid_m
    have := b.dim
    have := b.setup.sizes
    have := Bool.toNat_le a
    omega
  exact (Repair.fills_replace (fallback_full .sum l) (b.initial h a) s).1

end Layout

end PolylogExtractors.Expanded

end

/-! ## The rank test and correction for one linear suffix -/

section

namespace PolylogExtractors.Expanded.Layout
open Classical Finset JointCells PolylogExtractors.Dense

open JointChanges (Plan Port)
variable {γ : ℝ} {R G D H : ℕ} {I : Type} {N : I → ℕ} {v : I → ℕ → ℕ}
  {p : I → Plan} (h : LongRead H) (e : Port N v p) (b : ∀ i, Layout γ R G D H (p i))
  (a : Bool) {s : (i : I) → Word (p i).d} {x : (i : I) → Word (p i).n}

include e

theorem first_read (u : Program N v (fun i => number (s i)))
    (j : Program N v (fun i => number (x i))) :
    Program N v (fun i => number ((b i).initial h a (s i) (x i))) := by
  have d := h.call (i := fun i => (b i).long) e.ambient
    (e.width.sub ((Small.const 3).mul e.precision)) (e.precision.add (.const 3))
    (z := s) (u := x) u j
  exact d.extract (e.tail a) (.const 0)

theorem corrected (u : Program N v (fun i => number (s i)))
    (j : Program N v (fun i => number (x i))) :
    Program N v (fun i => number (((b i).make h a).H (s i) (x i))) := by
  let n := fun i => (p i).n
  let A := fun i => (b i).initial h a (s i)
  have r := Program.oneHot (e.ambient.ix n) (a:=fun i => i.2) e.ambient.index
  have l := Echelon.program_rank (L:=A) e.ambient (e.tail a) (fun i => (b i).dim.1)
    (fun i => ((b i).initial_ok h a).1 (s i))
    (first_read h (e.ix n) (fun i => b i.1) a (s:=fun i => s i.1)
      (x:=fun i => Pi.single i.2 1) (u.ix n) r)
  refine (l.branch (j.extract (e.tail a) (.const 0)) (first_read h e b a u j)).agree fun i => ?_
  change (if Program.truth (Function.Surjective (A i)) = 0 then _ else _) =
    number ((if Repair.fills id id (A i) then A i
      else window ((p i).m+a.toNat-(p i).d) 0) (x i))
  by_cases t : Function.Surjective (A i) <;> simp [Program.truth,Repair.fills,t]
  rfl

end PolylogExtractors.Expanded.Layout

end
