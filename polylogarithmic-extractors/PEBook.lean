module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PEBookTools

/-! # Estimates for both entropy regimes and the maps used in the applications -/

public section
noncomputable section

open scoped PolylogExtractors.Numerals

section PEHarvestLogSquare

namespace PolylogExtractors.Harvest.Scale

open Classical Finset Maximum

variable {n d : ℕ}

/-- Error exponent obtained by rounding up the square of log₂(2n). -/
@[expose] def bits (n : ℕ) : ℕ := ⌈(Real.logb 2 (↑(2*n:ℕ)))^2⌉₊

end PolylogExtractors.Harvest.Scale

end PEHarvestLogSquare

section PEDirectionRowProgram

namespace PolylogExtractors.Directions

variable {A : ℕ} {m r : DirectionCase A → ℕ}

/-- A direction instance, a valid row index and an input word. -/
abbrev CallsFor (r : DirectionCase A → ℕ) :=
  (i : DirectionCase A) × Fin (r i) × Word i.n

/-- Dimension and entropy registers for computing the direction list parameters. -/
abbrev listArgs (i : DirectionCase A) := registers [i.n, i.k]

/-- Registers specifying the direction instance, row index and binary input. -/
abbrev callArgs (z : CallsFor r) :=
  registers [z.1.n, z.1.k, z.2.1.val, number z.2.2]

/-- The uniform program clause from LinearDirections. -/
@[expose] def Computed (P : (i : DirectionCase A) → Fin (r i) → Lin i.n (m i)) : Prop :=
  Program (fun z : CallsFor r => z.1.n) callArgs
    (fun z => number (P z.1 z.2.1 z.2.2))

end PolylogExtractors.Directions

end PEDirectionRowProgram

section PEDirectionPairs

open Module

namespace PolylogExtractors.Directions

/-- The two containment properties used to find one row for both sources. -/
@[expose] def CoversPairs {n m l : ℕ} (k : ℕ) (M : Fin l → Lin n m) : Prop :=
  ∃ r : ℕ, ∃ P : Fin r → Lin n m, DirectionList k P ∧
    (∀ i, ∃ a, M a = P i) ∧ (∀ i j, i < j → ∃ a, M a = P i + P j)

/-- All size and program clauses of the original lemma remain available. -/
@[expose] def PairDirections : Prop :=
  ∃ A C : ℕ, 1 ≤ A ∧ 1 ≤ C ∧ ∃ m L : DirectionCase A → ℕ,
    (∀ i, (∃ j : ℕ, m i = 4 * 3^j) ∧
      i.n * i.k^C ≤ m i * (2*i.n)^C ∧ 1 ≤ L i ∧ L i * i.k^C ≤ (2*i.n)^C) ∧
    Program (fun i : DirectionCase A => i.n) listArgs m ∧
    Program (fun i : DirectionCase A => i.n) listArgs L ∧
    ∃ M : (i : DirectionCase A) → Fin (L i) → Lin i.n (m i),
      (∀ i, CoversPairs i.k (M i)) ∧ Computed M

end PolylogExtractors.Directions

end PEDirectionPairs

section PESharpContact

open Classical Finset

namespace PolylogExtractors.Bin

open Real Filter Topology

variable {R J m : ℕ} {z : Fin J → ℝ}

/-- Equal derivatives at `x` and `y` with `a-1 < x < a < y < a+1` and `q*x+(1-q)*y = a`. -/
@[expose] def Touch (f : ℝ → ℝ) (a q x y : ℝ) : Prop :=
  a-1 < x ∧ x < a ∧ a < y ∧ y < a+1 ∧ q*x+(1-q)*y=a ∧ deriv f x = deriv f y

end PolylogExtractors.Bin

end PESharpContact

section PESharpShape

open Classical Finset

namespace PolylogExtractors.Bin

open Real Filter Topology

variable {R J m : ℕ} {z : Fin J → ℝ}

/-- For `J ≥ 2`, each feasible allocation at normalized value `L` takes the unique `Touch` pair
for its lower-level frequency. -/
@[expose] def Form (f : ℝ → ℝ) (J : ℕ) (a L : ℝ) : Prop :=
  2 ≤ J → ∀ z : Fin J → ℝ, Feasible a z → (∑ i, f (z i)) / (J*a) = L →
    ∃ x y : ℝ, Set.range z = {x,y} ∧
      let q := (Nat.card {i // z i = x} : ℝ) / J
      Touch f a q x y ∧ ∀ x' y' : ℝ, Touch f a q x' y' → x' = x ∧ y' = y

/-- For each `b ≥ 16*a`, replacing `f x` by `√x/2` above `b` gives an attained normalized maximum
of `L` over feasible allocations. -/
@[expose] def Trim (f : ℝ → ℝ) (J : ℕ) (a L : ℝ) : Prop :=
  ∀ b : ℝ, 16*a ≤ b →
    let val := fun z : Fin J → ℝ => (∑ i, if b < z i then √(z i)/2 else f (z i)) / (J*a)
    (∃ z, Feasible a z ∧ val z = L) ∧ (∀ z, Feasible a z → val z ≤ L)

end PolylogExtractors.Bin

end PESharpShape

section PESharpLevels

open Classical Finset

namespace PolylogExtractors.Bin

open Real Filter Topology

variable {R J m : ℕ} {z : Fin J → ℝ}

/-- For positive `J,m`, Poisson attainment, `Form`, `Trim` and `psi J m ≤ 1/√(2em)`. For `R ≥
J*m`, binomial attainment, `Form` and two-sided comparison, with `Trim` if `R ≥ 128*m`. -/
@[expose] def BothLaws : Prop :=
  ∀ J m : ℕ, 0 < J → 1 ≤ m →
    (∃ z : Fin J → ℝ, Optimum m z) ∧ Form loss J m (psi J m) ∧
    Trim loss J m (psi J m) ∧ psi J m ≤ 1 / √(2 * exp 1 * m) ∧
    ∀ R : ℕ, J*(m:ℝ) ≤ R →
      (∃ z : Fin J → ℝ, Feasible m z ∧ binObjective R m z = phi R J m) ∧
      Form (binLoss R) J m (phi R J m) ∧
      (128*(m:ℝ) ≤ R → Trim (binLoss R) J m (phi R J m)) ∧
      (1-((m:ℝ)+1)/R) * psi J m ≤ phi R J m ∧ phi R J m ≤ psi J m

end PolylogExtractors.Bin

end PESharpLevels

section PEStrips

open Classical

namespace PolylogExtractors

namespace Strip

open Finset

variable {n m l r : ℕ}

/-- View a list of blocks as a single word. -/
@[expose] def pack (x : Fin r → Word l) : Word (r*l) :=
  fun i => x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

/-- Recover each block. -/
@[expose] def unpack (x : Word (r*l)) (i : Fin r) : Word l :=
  fun t => x (finProdFinEquiv (i,t))

end Strip

end PolylogExtractors

end PEStrips

section PEHarvestWindow

namespace PolylogExtractors.Harvest.Scale

open Classical Finset Maximum

variable {A C n k l s U : ℕ}

/-- Accuracy request at entropies `k` and `l` with no observed bits. -/
abbrev view (n k l b : ℕ) : Accuracy := ⟨⟨n,k,l,0,0⟩,b⟩

/-- Sufficient entropy per source when the error exponent is `bits n`. -/
abbrev cost (C n : ℕ) := 2*C*scale n^6

end PolylogExtractors.Harvest.Scale

end PEHarvestWindow

section PEDenseMenuEval

namespace PolylogExtractors.Dense.Binary

namespace View

/-- Decode the low `T.len` bits as field coordinates in the chosen basis. -/
@[expose] def read (T : View) (x : ℕ) := T.coord.symm (Place.word T.len x)

end View

end PolylogExtractors.Dense.Binary

end PEDenseMenuEval

section PEHarvestFan

namespace PolylogExtractors.Harvest.Scale

open Classical Finset Maximum

variable {A C n d a K : ℕ}

/-- Exponent in the logarithmic rank bound for depth d and size exponent a. -/
abbrev degree (d a : ℕ) := a*(2*d-1)+a+2

/-- Log rank budget for depth `d` and fan-in bounded by `2^(scale n ^ a)`. -/
abbrev rank (d a K n : ℕ) := 2*K*scale n ^ degree d a

/-- Coefficient in the entropy threshold after squaring the circuit rank budget. -/
abbrev price (C K : ℕ) := 4*C*(2*K+1)^2

/-- Exponent of the logarithmic scale in the circuit prediction threshold. -/
abbrev power (d a : ℕ) := 2+degree d a*2

/-- Extraction request for one observed circuit bit with error `1/2^(bits n)` when `n ≥ 1`. -/
abbrev task (d a K n x y : ℕ) : Goal := ⟨⟨n,x,y,1,rank d a K n⟩,2*bits n-2⟩

end PolylogExtractors.Harvest.Scale

end PEHarvestFan

section PEHarvestSpace

namespace PolylogExtractors.Harvest.Scale

open Classical Finset Maximum

variable {A C n k l s K : ℕ}

/-- Entropy allowance per side of a cut in a sequential source. -/
abbrev delay (n s b : ℕ) := s+Nat.clog 2 n+b+3

end PolylogExtractors.Harvest.Scale

end PEHarvestSpace

section PEBatch

open Classical

namespace PolylogExtractors

namespace Replace

open Finset

variable {X Y : Type} {μ : X → ℝ} {ν : Y → ℝ} {s : Finset X} {u : Finset Y}
  {b : Finset X × Finset Y} {t h ℓ k l m j N r : ℕ} {W : X → Y → Word t}

variable {I : Type} [Fintype I]

/-- Lay out a finite family of values with one ordering fixed throughout. -/
@[expose] def batch (f : I → Word l) :=
  Strip.pack fun i => f ((Fintype.equivFin I).symm i)

/-- Read a named coordinate. -/
@[expose] def block (i : I) (x : Word (Fintype.card I*l)) :=
  Strip.unpack x (Fintype.equivFin I i)

end Replace

end PolylogExtractors

end PEBatch

section PEDenseRaw

namespace PolylogExtractors.Dense.Seed

open Binary Finset Classical

variable {v : View} {n d m : ℕ}

/-- Read the word in field coordinates, padding or truncating to the field dimension. -/
@[expose] def embed (v : View) (x : Word n) : v.F := v.read (number x)

end PolylogExtractors.Dense.Seed

end PEDenseRaw

section PEPrefix

open Classical

namespace PolylogExtractors

namespace Compression

open Finset

variable {m l j n k d r a p R t u v b : ℕ}

open Replace

/-- The distinguished argument has index none. -/
abbrev Marks (r : ℕ) := Option (Fin r)

/-- A tuple with one distinguished entry. -/
abbrev Bundle (r n : ℕ) := Marks r → Word n

/-- The prefixes which will serve as evaluation points. -/
@[expose] def prefixes (p : ℕ) (W : Bundle r l) : Bundle r p :=
  fun i => window p 0 (W i)

end Compression

end PolylogExtractors

end PEPrefix

section PEScreen

open Classical

namespace PolylogExtractors

namespace Compression

open Finset

variable {m l j n k d r a p R t u v b : ℕ}

open Replace

/-- Real-valued indicator of an event. -/
@[expose] def ind (P : Prop) : ℝ := if P then 1 else 0

end Compression

end PolylogExtractors

end PEScreen

section PEThickSignals

open Classical

namespace PolylogExtractors.Thick

open Replace Compression

/-- Dimension of a tuple, using the same indexing as the seed. -/
abbrev width (r l : ℕ) := Fintype.card (Marks r) * l

/-- Projection onto the distinguished word of a tuple. -/
@[expose] def original (r l : ℕ) : Word (width r l) →ₗ[ZMod 2] Word l where
  toFun := Replace.block (none : Marks r)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end PolylogExtractors.Thick

end PEThickSignals

section PEBalanceLoopStatement

open Classical Finset

namespace PolylogExtractors

namespace Comparison

open Compression Thick

variable {r l d p : ℕ} {X Y : Type}

/-- Weighted tests off the frequencies exceptional on the current row. -/
@[expose] def Excludes [Fintype X] [Fintype Y] {n : ℕ}
    (S : X → Finset (Word n)) (h : ℕ) (μ : X → Y → ℝ) (U : X → Y → Word n) :=
  ∀ ξ, ∀ u : X → ℝ, ∀ v : Y → ℝ, Weight u → Weight v →
    |∑ x, ∑ y, if ξ ∈ S x then 0 else
      μ x y * u x * v y * phase ξ (U x y)| ≤ 1/(2:ℝ)^h

/-- Even after adding J exceptions, no nonzero sum can be localized
entirely in the distinguished word. Zero is available for padding. -/
@[expose] def Gap (r l J : ℕ) (S : Finset (Word (width r l))) :=
  0 ∈ S ∧ ∀ ξ : Fin J → Word (width r l), (∀ i, ξ i ∈ S) → ∀ v,
    ∑ i, ξ i = Flat.transpose (original r l) v → v = 0

/-- The two halves of the advice are the prefix and the sum of the
two local answers to the query specified by this prefix. -/
@[expose] def named (F : X → Bundle r l) (A B : X → Marks r → Word p → Word p)
    (x : X) (i : Marks r) : Word (p+p) :=
  let t := prefixes p (F x) i
  Fin.append t (A x i t + B x i t)

/-- Under `Excludes` and `Gap`, bound the signed sum of a centered test of magnitude ≤ 1 off
collisions with the original advice. -/
@[expose] def Controls (r l p d h J : ℕ) (C : Word l → Word (p+p) → Word d) : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y]
    (μ ν : X → Y → ℝ) (U : X → Y → Bundle r l) (S : X → Finset (Word (width r l))),
    (∀ x y, |ν x y| ≤ μ x y) → (∑ x, ∑ y, μ x y) ≤ 1 →
    Excludes S h μ (fun x y => Replace.batch (U x y)) →
    Excludes S h ν (fun x y => Replace.batch (U x y)) →
    (∀ x y, 0 < μ x y → Gap r l J (S x)) →
    ∀ (A : X → Marks r → Word p → Word p) (B : Y → Marks r → Word p → Word p)
      (f : Y → Word d → (Fin r → Word d) → ℝ),
      (∀ y a b, |f y a b| ≤ 1) → (∀ y b, ∑ a, f y a b = 0) →
      let D := named (fun z : X × Y => U z.1 z.2) (fun z => A z.1) (fun z => B z.2)
      let G := fun x y i => C (U x y i) (D (x,y) i)
      |∑ x, ∑ y, if ∀ i, D (x,y) (some i) ≠ D (x,y) none
        then ν x y * f y (G x y none) (fun i => G x y (some i)) else 0| ≤
          (∑ x, ∑ y, μ x y)/(2:ℝ)^(100*p) + 1/(2:ℝ)^((h:ℝ)/3)

/-- Advice requests whose word count is at most the ambient dimension. -/
abbrev Cases := {a : AdviceRequest // a.T ≤ a.n}

end Comparison

/-- Lemma 5.1. One algorithm handles every allowed number of rivals. -/
@[expose] def WeightedAdvice : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∃ l h J : Comparison.Cases → ℕ,
    (∀ i, let a := i.val
          let cost := C*a.T*(a.T.sqrt+1)
          a.p ≤ l i ∧ l i ≤ cost*a.p ∧ 100*a.T*a.p ≤ h i ∧ h i ≤ cost*a.p ∧
          1 ≤ J i ∧ J i ≤ cost) ∧
    Program (fun i : Comparison.Cases => i.val.T+i.val.p)
      (fun i => registers i.val.args) l ∧
    ∃ G : (i : Comparison.Cases) → Word (l i) → Word (i.val.p+i.val.p) → Word i.val.d,
      (∀ i, ∀ r : ℕ, r+1 ≤ i.val.T →
        Comparison.Controls r (l i) i.val.p i.val.d (h i) (J i) (G i)) ∧
      Program (fun z : (i : Comparison.Cases) × Word (l i) × Word (i.val.p+i.val.p) =>
          z.1.val.T + z.1.val.p)
        (fun z => registers (z.1.val.args ++ [number z.2.1, number z.2.2]))
        (fun z => number (G z.1 z.2.1 z.2.2))

end PolylogExtractors

end PEBalanceLoopStatement

section PEDenseLevel

namespace PolylogExtractors.Dense

open Finset Classical

variable {X Y X' Y' : Type} {w : ℕ} {P : X → Y → Prop} {S : Set Y}

/-- On S, the indicator is a finite sum of separate products with bounded coefficient mass. -/
@[expose] def Level (P : X → Y → Prop) (S : Set Y) (w : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (c : I → ℝ) (A : I → X → ℝ) (B : I → Y → ℝ),
    (∑ i, |c i|) ≤ 2^w ∧ (∀ i, Weight (A i)) ∧ (∀ i, Weight (B i)) ∧
    ∀ x y, y ∈ S → (if P x y then (1:ℝ) else 0) = ∑ i, c i * (A i x*B i y)

end PolylogExtractors.Dense

end PEDenseLevel

section PEDenseDisclose

namespace PolylogExtractors.Dense

open Finset Classical

/-- One extra label bit is harmless. This convention handles a nonintegral rate. -/
@[expose] def width (γ : ℝ) (n : ℕ) := ⌈γ*n/4⌉₊

/-- On each fiber of `c`, observation indicators have product expansions of coefficient mass ≤
`2^w`. -/
@[expose] def OnParts {X Y U : Type} {t : ℕ} (c : Y → Word t) (A : X → Y → U)
    (w : ℕ) : Prop :=
  ∀ i u, Level (fun x y => A x y = u) {y | c y = i} w

end PolylogExtractors.Dense

end PEDenseDisclose

section PEDenseCellStatement

namespace PolylogExtractors.Dense

open Classical

/-- Dense source entropy cost, quadratic in moment order and linear in observation rank
parameter. -/
abbrev cellCharge (p : CellCase) := p.H^2 * (scale p.n+p.u+p.r) + p.H*p.ρ

end PolylogExtractors.Dense

end PEDenseCellStatement

section PEExpandedFull

open Classical Finset

namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan

/-- Original joint-seed assumptions with supports of arbitrary allowed sizes. -/
structure Full (q : Experiment) : Prop extends Basic q where
  observation : Observed q.A q.p.ρ
  generator : q.p.need.joint q.G
  enough : q.p.need.k ≤ q.ky

end PolylogExtractors.Expanded.Experiment

end PEExpandedFull

section PEQuestionRecovery

open Classical Finset

namespace PolylogExtractors.Recovery

variable {m : Mode} {p : Context} {l : ℕ} {F : Word p.n → Word p.n → Word l}

/-- Both entropies fit the input length and exceed the observation width. -/
@[expose] def Range (p : Context) :=
  p.k₁ ≤ p.n ∧ p.k₂ ≤ p.n ∧ p.u < p.small

/-- At different thresholds, only the second summand is disclosed. -/
@[expose] def recover (p : Context) (m : Mode) {l : ℕ}
    (F : Word p.n → Word p.n → Word l) : Prop :=
  if m = .sum ∧ p.k₁ ≠ p.k₂ then ∀ y, Function.Injective (fun x => F x y)
  else Reveals m F

/-- Extraction error retaining only the second summand alongside the observation at unequal sum
thresholds. -/
@[expose] def loss (p : Context) (m : Mode) {l : ℕ}
    (μ ν : Word p.n → ℝ) (A : Word p.n → Word p.n → Word p.u)
    (F : Word p.n → Word p.n → Word l) :=
  if m = .sum ∧ p.k₁ ≠ p.k₂ then
    distance μ ν (fun _ _ => 1) (fun x y => (y,A x y)) F
  else error m μ ν A F

/-- Cases where the extra bit allows the entire pair or sum to be encoded. -/
abbrev Feasible (m : Mode) :=
  {p : Context // Range p ∧ capacity p.n m ≤ p.available m + 1 - p.u}

/-- Uniformly encode the full pair or sum using the feasible extra bit. -/
@[expose] def Copy (m : Mode) : Prop :=
  Construct (fun i : Feasible m => i.val.n)
    (fun i => i.val.available m + 1 - i.val.u)
    (fun i => [i.val.n,i.val.k₁,i.val.k₂,i.val.u])
    (fun _ F => Reveals m (fun x y => F (read m x y)))

/-- Each mode admits `Copy`. In `Range` with `l+u` above available entropy, one extra bit with
`recover` gives `l ≥ capacity` and worst-case loss ≤ ½. Otherwise a one-sided `Observed A 0`
can force loss > ½. -/
@[expose] def Criterion : Prop :=
  ∀ m : Mode, Copy m ∧
    ∀ (p : Context) (l : ℕ) (F : Word p.n → Word p.n → Word l),
      Range p → p.available m < l+p.u →
      let ok := l+p.u = p.available m + 1 ∧ recover p m F
      (ok → capacity p.n m ≤ l ∧ ∀ μ ν, Source μ p.k₁ → Source ν p.k₂ →
        ∀ A : Word p.n → Word p.n → Word p.u, loss p m μ ν A F ≤ 1/2) ∧
      (¬ ok → ∃ μ ν A, Source μ p.k₁ ∧ Source ν p.k₂ ∧ Separate A ∧ Observed A 0 ∧
        1/2 < loss p m μ ν A F)

end PolylogExtractors.Recovery

end PEQuestionRecovery

section PEDenseManyBias

namespace PolylogExtractors.Dense.Seed

open Binary RatTest Polynomial Finset Classical

variable {U Y I : Type} [Fintype U] [Fintype Y] [Fintype I] [DecidableEq I]
  {n h k d R G A m D : ℕ} {μ : U → ℝ} {η : Y → ℝ} {S : Set (Word n)}

/-- Field coordinates and no pole are only required on the indicated part. -/
@[expose] def RationalOn (v : View) (D : ℕ) (S : Set (Word n)) (g : Word n → Word n) : Prop :=
  ∃ K : Term v.F, K.Deg D ∧ ∀ y ∈ S,
    K.Regular (embed v y) ∧ K.val (embed v y) = embed v (g y)

end PolylogExtractors.Dense.Seed

end PEDenseManyBias

section PEExpandedStatement

namespace PolylogExtractors.Expanded

open Classical Finset PolylogExtractors.Dense Dense.Binary

open JointChanges (Plan)

/-- The observation width is v.obs and the logarithmic coefficient budget is v.ρ. -/
abbrev charge (v : ListCase) :=
  (v.t+1)^2 * Nat.clog 2 (2*(v.t+1)) * (scale v.n+v.b+v.obs) + (v.t+1)*v.ρ

/-- Positive precision and change count, with sufficient entropy at rate at most half. -/
@[expose] def valid (B : ℕ) (v : ListCase) :=
  1 ≤ v.n ∧ 2*v.k ≤ v.n ∧ 1 ≤ v.b ∧ 1 ≤ v.t ∧ B*charge v ≤ v.k

end PolylogExtractors.Expanded

end PEExpandedStatement

section PEShortfallAdverse

open Classical Finset

namespace PolylogExtractors.Shortfall

variable {n m u R : ℕ}

/-- Distance from uniform retaining the observation and, for sums, the second summand. -/
@[expose] def adv (mode : Mode) (μ ν : Word n → ℝ) (A : Word n → Word n → Word u)
    (F : Word n → Word n → Word m) :=
  bif mode then distance μ ν (fun _ _ => 1) (fun x y => (y,A x y)) F
  else distance μ ν (fun _ _ => 1) A F

end PolylogExtractors.Shortfall

end PEShortfallAdverse

section PECoordinatesClaim

open Classical Finset

namespace PolylogExtractors.Coordinates

open PolylogExtractors.Dense Dense.Binary

open JointChanges (Plan)

/-- Changes on the dense summand are rational on each part in the given coordinates. -/
@[expose] def robust (γ : ℝ) (V : ℕ → View) (D : ℕ) (v : ListCase) {l : ℕ}
    (F : Word v.n × Word v.n → Word l) : Prop :=
  ∀ k : ℕ, (1/2+γ)*v.n ≤ k → ∀ μ ν, Source μ v.k → Source ν k →
  ∀ (c : Word v.n → Word (width γ v.n)) (A : Word v.n → Word v.n → Word v.obs),
    OnParts c A v.ρ → ∀ f g : Changes v.n v.t,
    (∀ i j, Dense.Seed.RationalOn (V v.n) D {y | c y = i} (g j)) →
    distance μ ν (fun _ _ => 1) (fun x y => (y,A x y,reports .sum f g F x y))
      (fun x y => F (read .sum x y)) ≤ v.eps

/-- The trinomial power basis followed by r ordered quadratic extensions.
The low half encodes the constant coefficient and the high half the coefficient of T. -/
@[expose] def towerBasis (j : ℕ) : ℕ → View → Prop
  | 0, v =>
      v.len = 2*3^j ∧ v.width = v.len ∧ v.c = v.θ^(3^j) ∧ v.θ^v.len = 1+v.c ∧
        ∀ x : v.F, x = ∑ i : Fin v.len, v.coord x i • (v.θ^i.val)
  | r+1, v =>
      ∃ u : View, towerBasis j r u ∧ v.len = u.len+u.len ∧ v.width = u.width ∧
        ∃ pair : u.F → u.F → v.F, v.c = pair 0 u.c ∧ v.θ = pair u.θ 0 ∧
          (∀ x y, number (v.coord (pair x y)) = number (Fin.append (u.coord x) (u.coord y))) ∧
          ∀ x y a b, pair x y * pair a b = pair (x*a + u.c*y*b) (x*b + y*a + y*b)

/-- A common height bound and the least admissible degree at each input length. -/
@[expose] def leastTower (V : ℕ → View) : Prop :=
  (∀ n, n ≤ (V n).len) ∧
    ∃ R : ℕ, ∀ n,
      (∃ r j : ℕ, r ≤ R ∧ towerBasis j r (V n)) ∧
      ∀ r j : ℕ, r ≤ R → n ≤ 2^(r+1)*3^j → (V n).len ≤ 2^(r+1)*3^j

/-- One coordinate system for each input width, common to both programs and all partitions. -/
@[expose] def construction (γ : ℝ) (D : ℕ) : Prop :=
  ∃ B C : ℕ, ∃ V : ℕ → View, 1 ≤ B ∧ 1 ≤ C ∧
    leastTower V ∧ (∀ v, Expanded.valid B v → (V v.n).len ≤ 2*v.n) ∧
    Construct (fun i : {v : ListCase // Expanded.valid B v} => i.val.n)
      (fun i => i.val.m) (fun i => i.val.args)
      (fun i F => robust γ V D i.val F ∧ i.val.onto .sum F ∧
        (Plan.mk i.val .sum C).alphabet false F) ∧
    Construct (fun i : {v : ListCase // Expanded.valid B v ∧ v.second} => i.val.n)
      (fun i => i.val.m+1) (fun i => i.val.args)
      (fun i F => robust γ V D i.val F ∧ (Plan.mk i.val .sum C).alphabet true F)

/-- No assumption about the competitors' coordinate systems is needed. -/
@[expose] def bounds (γ : ℝ) (D : ℕ) : Prop :=
  ∃ B : ℕ, 1 ≤ B ∧ ∀ v, Expanded.valid B v → ∀ (V : ℕ → View) l, ∀ F : Word v.n × Word v.n → Word l,
    robust γ V D v F →
      l ≤ v.m+1 ∧ (v.first ∨ v.blocked ∨ v.onto .sum F → l ≤ v.m) ∧
        (v.t = 1 ∨ 2 ≤ v.b ∧ v.t ≤ 2^v.b → l ≤ v.m)

end PolylogExtractors.Coordinates

end PECoordinatesClaim

section PEPricedAccuracy

open Classical Finset

namespace PolylogExtractors.JointCells

open Real

variable {J R L H B : ℕ} {p : CellCase} {m : Mode} {A : Obs p} {a : ℝ}

/-- Binomial trial count `2^(p.lack m + p.r)` including the extra output loss. -/
@[expose] def volume (p : CellCase) (m : Mode) :=
  2^(p.toContext.lack m + p.r)

/-- Optimal normalized binomial deficit across all observation values at load `2^p.r`. -/
@[expose] def Profile (p : CellCase) (m : Mode) :=
  phi (volume p m) (2^p.u) (load p)

/-- Additive error allowance, exponentially small in `H` in the sharp case. -/
@[expose] def fee (sharp : Bool) (H : ℕ) (x : ℝ) :=
  if sharp then 5/2^H else 2400003/((H:ℝ)*√x)

end PolylogExtractors.JointCells

end PEPricedAccuracy

section PEDensityCases

namespace PolylogExtractors.Density

open Classical Finset PolylogExtractors.Dense JointCells Maximum

/-- The comparison always keeps Y together with the observation. -/
@[expose] def Strong (γ : ℝ) (p : Context) {l : ℕ} (ε : ℝ)
    (F : Word p.n × Word p.n → Word l) :=
  ∀ μ ν : Word p.n → ℝ, Source μ p.k₁ → Source ν p.k₂ →
    ∀ (c : Word p.n → Word (Dense.width γ p.n)) (A : Word p.n → Word p.n → Word p.u),
      OnParts c A p.ρ →
      Shortfall.adv .sum μ ν A (fun x y => F (read .sum x y)) ≤ ε

/-- Second entropy rate ≥ ½ + γ and sufficient first entropy at rate ≤ ½. -/
abbrev valid (γ : ℝ) (C : ℕ) (p : Goal) :=
  1 ≤ p.n ∧ 2*p.k₁ ≤ p.n ∧ p.k₂ ≤ p.n ∧ (1/2+γ)*p.n ≤ p.k₂ ∧
    C*(scale p.n+p.u+p.r+p.ρ) ≤ p.k₁

/-- Admissible entropy and observation parameters for the dense sum length theorem. -/
abbrev LengthCases (γ : ℝ) (C : ℕ) := {p : Goal // valid γ C p}

/-- Every longer map fails for some sources and an observation of the first input. -/
@[expose] def Limit (p : Goal) : Prop :=
  ∀ (l : ℕ) (ε : ℝ), 0 ≤ ε → (2:ℝ)^(p.r+2)*ε^2 = 1 → p.length .sum p.r < l →
    ∀ F : Word p.n → Word p.n → Word l, ∃ μ ν, ∃ f : Word p.n → Word p.u,
      Source μ p.k₁ ∧ Source ν p.k₂ ∧ ε < Shortfall.adv .sum μ ν (fun x _ => f x) F

/-- Half-bit lengths, including the one-sided optimality statement for maps on pairs. -/
@[expose] def Length (γ : ℝ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧
    Construct (fun i : LengthCases γ C => i.val.n)
      (fun i => i.val.length .sum i.val.r) (fun i => i.val.data)
      (fun i F => i.val.u+i.val.r+24 ≤ i.val.small ∧
        (∀ ε : ℝ, 0 ≤ ε → (2:ℝ)^(i.val.r+2)*ε^2 = 1 →
          Strong γ i.val.toContext ε F) ∧ Limit i.val)

/-- Dense sum parameters supporting `H` moments for `H` a positive multiple of four. -/
abbrev CurveCases (γ : ℝ) (C : ℕ) :=
  {p : CellCase // 1 ≤ p.n ∧ 2*p.k₁ ≤ p.n ∧ p.k₂ ≤ p.n ∧ (1/2+γ)*p.n ≤ p.k₂ ∧
    4 ≤ p.H ∧ 4 ∣ p.H ∧ C*cellCharge p ≤ p.k₁}

/-- Binomial deficit benchmark for sum extraction with the dense summand disclosed. -/
abbrev profile (p : CellCase) :=
  JointCells.Profile p .sum

/-- Additive allowance above the dense sum benchmark at the chosen moment order. -/
abbrev slack (p : CellCase) (b : Bool) :=
  JointCells.fee b p.H (JointCells.load p)

/-- A first-input observation forces error at least the profile minus a finite correction. -/
@[expose] def ProfileBound (p : CellCase) : Prop :=
  ∀ F : Word p.n → Word p.n → Word (p.length .sum p.r),
    ∃ μ ν, ∃ f : Word p.n → Word p.u, Source μ p.k₁ ∧ Source ν p.k₂ ∧
      profile p - 13*Real.sqrt (load p) * (2^p.u/(2:ℝ)^p.k₁) ≤
        Shortfall.adv .sum μ ν (fun x _ => f x) F

/-- Uniform dense sum extraction and a converse, both measured against the binomial profile. -/
@[expose] def Curve (γ : ℝ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧
    Construct (fun i : CurveCases γ C => i.val.n)
      (fun i => i.val.length .sum i.val.r) (fun i => i.val.args ++ [i.val.r,i.val.H])
      (fun i F => i.val.u+i.val.r ≤ i.val.small ∧
        (∀ b : Bool, (b = true → min (2^(i.val.lack .sum+i.val.r)) (128*2^i.val.r) ≤ i.val.H) →
          Strong γ i.val.toContext (profile i.val + slack i.val b) F) ∧
          ProfileBound i.val)

end PolylogExtractors.Density

end PEDensityCases

section PECoordinatesSample

open Classical Finset

namespace PolylogExtractors.Coordinates

/-- Entropy rate one half and residue four at error one half. -/
@[expose] def sample (j u w : ℕ) : ListCase :=
  ⟨2*(5*j+4+u),5*j+4+u,1,4,u,w⟩

end PolylogExtractors.Coordinates

end PECoordinatesSample

section PEPricedBounded

open Classical Finset

namespace PolylogExtractors.JointCells

open Real

variable {J R L H B : ℕ} {p : CellCase} {m : Mode} {A : Obs p} {a : ℝ}

/-- Suffix length in bits, combining the observed entropy deficit and output loss. -/
@[expose] def suffix (p : CellCase) (m : Mode) := p.toContext.lack m + p.r

/-- One plus the suffix bits remaining after removing ⌊log₂ H⌋ bits. -/
@[expose] def bits (p : CellCase) (m : Mode) := 1 + (suffix p m - Nat.log 2 p.H)

/-- Ceiling log₂ of the smaller of moment order and volume, bounded below by one. -/
@[expose] def layers (p : CellCase) (m : Mode) :=
  Nat.clog 2 (max 2 (min p.H (volume p m)))

/-- Base entropy cost for the suffix permutation before accounting for observation rank. -/
@[expose] def size (p : CellCase) (m : Mode) :=
  scale p.n + p.H * bits p m * layers p m

end PolylogExtractors.JointCells

end PEPricedBounded

section PEHonestBounds

open Classical Finset

namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan

variable {q : Experiment}

/-- Weighted bounds on `√mean * U` and `U²` over uniform trials, with `U` the normalized centered
seed count. -/
@[expose] def SignedMoments : Prop :=
  ∀ q : Experiment, q.Full → ∀ Q : q.Row → q.Ω → ℝ, (∀ r s, 0 ≤ Q r s ∧ Q r s ≤ 2) →
    |avg (fun z : q.Trial => Q z.1 z.2.1 * Real.sqrt (q.mean z.1) * q.U z)| ≤ q.p.δ^10 ∧
    avg (fun z : q.Trial => Q z.1 z.2.1 * q.U z^2) ≤
      avg (fun z : q.Trial => Q z.1 z.2.1 * ((Nat.card q.Ω : ℝ)*q.prob z.2.1.val)) + 8*q.p.δ

end PolylogExtractors.Expanded.Experiment

end PEHonestBounds

section PEExpandedProtection

namespace PolylogExtractors.Expanded

open Classical Finset

/-- The disclosed input is uniform. All changes on that input are constant. -/
@[expose] def rowError {n l t u : ℕ} (mode : Mode) (F : Word n × Word n → Word l)
    (p : Word n → ℝ) (a : Word n → Word u) (f : Changes n t) (y₀ : Word n) : ℝ :=
  distance p (flat univ) (fun _ _ => 1)
    (fun x y => (y,a x,reports mode f (fun _ _ => y₀) F x y))
    (fun x y => F (read mode x y))

/-- Target error with a uniform disclosed input and one common replacement on that side. -/
@[expose] def Protected (v : ListCase) (mode : Mode) {l : ℕ}
    (F : Word v.n × Word v.n → Word l) : Prop :=
  ∀ p, Source p v.k → ∀ (a : Word v.n → Word v.obs) (f : Changes v.n v.t) (y₀ : Word v.n),
    rowError mode F p a f y₀ ≤ v.eps

end PolylogExtractors.Expanded

end PEExpandedProtection

section PEDenseHashStatement

namespace PolylogExtractors.Dense

open Classical Finset JointCells

/-- Entropies are in input order. The short support is first. -/
structure HashJob extends Context where
  /-- Extra output loss beyond observation width, twice the error exponent minus two. -/
  r : ℕ

namespace HashJob

/-- Reverse entropy order to use the second source’s entropy for the sum length. -/
@[expose] def rev (p : HashJob) : CellCase :=
  ⟨⟨p.n,p.k₂,p.k₁,p.u,p.ρ⟩,p.r,4⟩

/-- Base hash budget combining dimension scale, observation width and output loss. -/
abbrev B (p : HashJob) := scale p.n+p.u+p.r

/-- Required entropy scale including the logarithmic read overhead and observation budget. -/
abbrev charge (p : HashJob) := p.B * readRatio p.B p.n + p.ρ

end HashJob

end PolylogExtractors.Dense

end PEDenseHashStatement

section PESharpChanges

open Classical Finset

namespace PolylogExtractors.JointChanges

variable {A : ℕ}

/-- For suitable `C`, `Valid A C v` limits secure outputs to `v.m+1` bits, or `v.m` under
`first`, `blocked`, `onto` or `v.t ≤ v.cutoff`. -/
@[expose] def Bounds (A : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ (v : ListCase) (mode : Mode), Valid A C v →
    ∀ l : ℕ, ∀ F : Word v.n × Word v.n → Word l, secure v mode F →
      l ≤ v.m + 1 ∧ (v.first ∨ v.blocked ∨ v.onto mode F → l ≤ v.m) ∧
        (v.t = 1 ∨ 2 ≤ v.b ∧ v.t ≤ 2^v.b → l ≤ v.m)

end PolylogExtractors.JointChanges

end PESharpChanges

section PEDensityStatement

namespace PolylogExtractors.Density

open Classical Finset PolylogExtractors.Dense JointCells Maximum

open scoped Pointwise

/-- Input words carrying nonzero mass under `ν`. -/
abbrev support {n : ℕ} (ν : Word n → ℝ) := univ.filter fun y => ν y ≠ 0

/-- The triple sum of the support has at most `2^(k+Δ)` elements. -/
@[expose] def Triple {n : ℕ} (ν : Word n → ℝ) (k Δ : ℕ) :=
  let S := support ν
  (S + S + S).card ≤ 2^(k+Δ)

/-- The second source has `k₂ ≥ (¾+γ)n`, or `k₂ ≥ (½+γ)n + Δ` with `Triple ν k₂ Δ` for some `Δ ≥
4`. -/
@[expose] def Large (γ : ℝ) (p : HashJob) (ν : Word p.n → ℝ) :=
  (3/4+γ)*p.n ≤ p.k₂ ∨
    ∃ Δ : ℕ, 4 ≤ Δ ∧ (1/2+γ)*p.n + Δ ≤ p.k₂ ∧ Triple ν p.k₂ Δ

/-- Separate inputs may use X as the first argument. In sum mode disclose X. -/
@[expose] def excess {n u l : ℕ} (m : Mode) (μ ν : Word n → ℝ)
    (A : Word n → Word n → Word u) (F : Word n → Word n → Word l) :=
  bif m then distance μ ν (fun _ _ => 1) (fun x y => (x,A x y)) F
  else distance μ ν (fun _ _ => 1) A F

/-- Target error under partwise observations when the second source is `Large`, retaining the
first input for sums. -/
@[expose] def Retains (γ : ℝ) (p : HashJob) (m : Mode) (F : Output p.rev m) :=
  ∀ μ ν : Word p.n → ℝ, Source μ p.k₁ → Source ν p.k₂ → Large γ p ν →
    ∀ (c : Word p.n → Word (Dense.width γ p.n)) (A : Word p.n → Word p.n → Word p.u),
      OnParts c A p.ρ → ∀ ε : ℝ, 0 ≤ ε → (2:ℝ)^(p.r+2)*ε^2 = 1 →
        excess m μ ν A (fun x y => F (read m x y)) ≤ ε

/-- A competing map is given both inputs. For either rate alternative the
triple sum of the second support has size at most 2^(k₂+4). -/
@[expose] def Tight (γ : ℝ) (p : HashJob) (m : Mode) :=
  (m = .sum → 4 ≤ p.n-p.k₂+p.u) →
  ∀ (l : ℕ) (ε : ℝ), 0 ≤ ε → (2:ℝ)^(p.r+2)*ε^2 = 1 → p.rev.length m p.r < l →
    ∀ F : Word p.n → Word p.n → Word l, ∃ μ ν, ∃ f : Word p.n → Word p.u,
      Source μ p.k₁ ∧ Source ν p.k₂ ∧ Triple ν p.k₂ 4 ∧ Large γ p ν ∧
      ε < excess m μ ν (fun x y => if m = .pair then f x else f y) F

/-- Hash jobs with `n ≥ 1`, `C*charge ≤ k₁ ≤ n/2` and `min((¾+γ)n, (½+γ)n+4) ≤ k₂ ≤ n`. -/
abbrev HashCases (γ : ℝ) (C : ℕ) :=
  {p : HashJob // 1 ≤ p.n ∧ 2*p.k₁ ≤ p.n ∧ p.k₂ ≤ p.n ∧
    ((3/4+γ)*p.n ≤ p.k₂ ∨ (1/2+γ)*p.n + 4 ≤ p.k₂) ∧ C*p.charge ≤ p.k₁}

/-- One evaluation algorithm per mode for both alternatives and all observations. -/
@[expose] def Hash (γ : ℝ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ m : Mode,
    Construct (fun i : HashCases γ C => i.val.n)
      (fun i => i.val.rev.length m i.val.r) (fun i => i.val.args ++ [i.val.r])
      (fun i F => i.val.u+i.val.r+24 ≤ i.val.small ∧
        Retains γ i.val m F ∧ Tight γ i.val m)

/-- Dense length and profile guarantees, with hashing for margins `0 < γ < 1/4`. -/
@[expose] def Claims : Prop :=
  (∀ γ : ℝ, 0 < γ → γ < 1/2 → Length γ ∧ Curve γ) ∧
  (∀ γ : ℝ, 0 < γ → γ < 1/4 → Hash γ)

end PolylogExtractors.Density

end PEDensityStatement

section PEPricedPermit

open Classical Finset

namespace PolylogExtractors.JointCells

open Real

variable {J R L H B : ℕ} {p : CellCase} {m : Mode} {A : Obs p} {a : ℝ}

/-- Entropy cost of suffix permutation with the observation factor `(p.ρ+1)^2`. -/
@[expose] def permCost (p : CellCase) (m : Mode) := (p.ρ+1)^2 * size p m

end PolylogExtractors.JointCells

end PEPricedPermit

section PESharpScreen

open Classical Finset

namespace PolylogExtractors.JointCells

open Real Highest

variable {A C B n k ρ t s : ℕ} {m : Mode} {p : CellCase}

/-- Cost of the general factorial moment construction before applying the rate condition. -/
@[expose] def generalCost (p : CellCase) :=
  p.H^6 * Nat.clog 2 (2*p.H) * (scale p.n + p.u + p.r)

/-- Admissibility via either the general moment bound or the suffix permutation bound. -/
structure Screen (A C : ℕ) (p : CellCase) (m : Mode) : Prop where
  len : 1 ≤ p.n
  one : p.k₁ ≤ p.n
  two : p.k₂ ≤ p.n
  four : 4 ≤ p.H
  dvd : 4 ∣ p.H
  fits :
    sufficient A p.n p.small p.ρ (C*generalCost p) ∨ C*permCost p m ≤ p.small

/-- Uniform maps attain the binomial profile up to the applicable moment allowance. -/
@[expose] def Curve (A : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ m : Mode,
    let E := {p : CellCase // Screen A C p m}
    Construct (fun i : E => i.val.n)
      (fun i => i.val.length m i.val.r)
      (fun i => i.val.args ++ [i.val.r,i.val.H])
      (fun i F => i.val.u + i.val.r ≤ i.val.small ∧
        ∀ b : Bool, (b = true → min (volume i.val m) (128*2^i.val.r) ≤ i.val.H) →
        secure i.val.toContext m (Profile i.val m + fee b i.val.H (load i.val)) F)

end PolylogExtractors.JointCells

end PESharpScreen

section PEHarvestHierarchy

namespace PolylogExtractors.Harvest.Scale

open Classical Finset Maximum

/-- Input length and entropy thresholds for resisting prediction by bounded-depth circuits. -/
structure Instance (d a K C : ℕ) where
  /-- Common bit length of the two source words. -/
  n : ℕ
  /-- Min-entropy required of the first source. -/
  x : ℕ
  /-- Min-entropy required of the second source. -/
  y : ℕ
  hn : 2 ≤ n
  hx : x ≤ n
  hy : y ≤ n
  fit : price C K * scale n ^ power d a ≤ min x y

variable {d a K C A : ℕ}

/-- Extraction parameters for the single observed circuit bit in this instance. -/
abbrev Instance.goal (i : Instance d a K C) := task d a K i.n i.x i.y

/-- For `1 ≤ L ≤ scale p.n ^ a`, `ObservationTree (2^L) d` has advantage ≤ `1/2^(bits p.n)` on
balanced output predicates. -/
@[expose] def CircuitBound (d a : ℕ) (p : Goal) (m : Mode) {l : ℕ}
    (F : Word p.n × Word p.n → Word l) :=
  ∀ B : Word l → Prop, BalancedPredicate B →
    ∀ μ ν : Word p.n → ℝ, Source μ p.k₁ → Source ν p.k₂ →
      ∀ L : ℕ, 1 ≤ L → L ≤ scale p.n ^ a →
        ∀ G : Word p.n → Word p.n → Prop, ObservationTree (2^L) d G →
        |(∑ x, ∑ y, μ x * ν y * (if G x y ↔ B (F (read m x y)) then 1 else 0)) - 1/2| ≤
          1/(2:ℝ)^bits p.n

end PolylogExtractors.Harvest.Scale

end PEHarvestHierarchy

section PESharpExact

open Classical Finset

namespace PolylogExtractors.Maximum

open Highest

variable {A C : ℕ} {m : Mode} {T P Q : Goal → Prop} {L : Goal → ℕ}

/-- With 24 spare entropy bits, lengths above `optimalBits` fail under some first-input
observation. -/
@[expose] def Impossible : Prop :=
  ∀ (p : Goal) (mode : Mode) (l : ℕ) (ε : ℝ),
    p.k₁ ≤ p.n → p.k₂ ≤ p.n → p.u+p.r+24 ≤ p.small →
    0 ≤ ε → (2:ℝ)^(p.r+2)*ε^2 = 1 → p.optimalBits mode p.r < l →
    ∀ F : Word p.n × Word p.n → Word l,
      ∃ μ ν, ∃ f : Word p.n → Word p.u, Source μ p.k₁ ∧ Source ν p.k₂ ∧
        Observed (fun x (_ : Word p.n) => f x) p.ρ ∧
        ε < Shortfall.adv mode μ ν (fun x _ => f x) (fun x y => F (read mode x y))

end PolylogExtractors.Maximum

end PESharpExact

section PESharpError

open Classical Finset

namespace PolylogExtractors.JointCells

open Real Highest

variable {A C B n k ρ t s : ℕ} {m : Mode} {p : CellCase}

/-- Some map at the prescribed length guarantees error at most `ε`. -/
@[expose] def achieves (p : CellCase) (m : Mode) (ε : ℝ) :=
  ∃ F : Output p m, secure p.toContext m ε F

/-- Infimum of achievable worst-case errors at the prescribed output length. -/
@[expose] def bestError (p : CellCase) (m : Mode) : ℝ :=
  sInf {ε : ℝ | achieves p m ε}

/-- Finite support correction for the lower bound using a first-input observation. -/
@[expose] def correction (p : CellCase) (m : Mode) :=
  13*√(load p) * ((2:ℝ)^p.u/2^p.k₁ + if m = .pair then 1/(2:ℝ)^p.k₂ else 0)

/-- Corresponding correction when the second input is observed in pair mode. -/
@[expose] def swapped (p : CellCase) :=
  13*√(load p) * ((2:ℝ)^p.u/2^p.k₂ + 1/(2:ℝ)^p.k₁)

end PolylogExtractors.JointCells

end PESharpError

section PESharpMinimax

open Classical Finset

namespace PolylogExtractors.JointCells

open Real Highest

variable {A C B n k ρ t s : ℕ} {m : Mode} {p : CellCase}

/-- Lower and upper bounds on minimax error around the binomial profile. -/
@[expose] def Bracket (p : CellCase) (m : Mode) : Prop :=
  let E := bestError p m
  Profile p m - correction p m ≤ E ∧
    (m = .pair → Profile p m - swapped p ≤ E) ∧
    E ≤ Profile p m + 2400003/((p.H:ℝ)*√(load p)) ∧
    (min (volume p m) (128*2^p.r) ≤ p.H → E ≤ Profile p m + 5/(2:ℝ)^p.H)

end PolylogExtractors.JointCells

end PESharpMinimax

section PESharpResult

open Classical Finset

namespace PolylogExtractors.JointCells

open Real Highest

variable {A C B n k ρ t s : ℕ} {m : Mode} {p : CellCase}

/-- Uniform construction, finite minimax bounds and quantitative approximation by the Poisson
profile. -/
@[expose] def ErrorProfileAt (A : ℕ) : Prop :=
  Curve A ∧ ∃ C : ℕ, 1 ≤ C ∧ ∀ (p : CellCase) (m : Mode),
    Screen A C p m → Bracket p m ∧
      ∀ W : ℕ, 1 ≤ W → W ≤ p.H → W ≤ p.toContext.lack m →
        |bestError p m - psi (2^p.u) (load p)| * √(load p) ≤ 2400003 / W

end PolylogExtractors.JointCells

end PESharpResult

section PEProfileEndProgram

open Classical Finset

namespace PolylogExtractors.ChangeCurve

/-- An admissible parameter choice and two input words for a fixed mode. -/
abbrev Requests (D : Mode → Case → Prop) (m : Mode) :=
  (p : {p // D m p}) × Word p.val.n × Word p.val.n

/-- One polynomial-time program per mode evaluates the family throughout its admissible domain. -/
@[expose] def Uniform (D : Mode → Case → Prop) (G : (m : Mode) → (p : Case) → p.Map) :=
  ∀ m, Program (fun z : Requests D m => z.1.val.n)
    (fun z => registers (z.1.val.args ++ [number z.2.1,number z.2.2]))
    (fun z => number (G m z.1.val z.2))

end PolylogExtractors.ChangeCurve

end PEProfileEndProgram

section PEProfileEndHalf

open Classical Finset

namespace PolylogExtractors.ChangeCurve

/-- The construction attains length `n` at error one half. Any map meeting this target
at length `p.l` must have `p.l ≤ n`. The statement `Paper.extraBit` lets `p.l` vary. -/
@[expose] def Exact (D : Mode → Case → Prop) (G : (b : Mode) → (p : Case) → p.Map)
    (p : Case) (n : ℕ) (b : Mode) :=
  let q := {p with l := n}
  D b q ∧ q.protects b (G b q) (1/2) ∧
  ∀ F, p.protects b F (1/2) → p.l ≤ n

end PolylogExtractors.ChangeCurve

end PEProfileEndHalf
