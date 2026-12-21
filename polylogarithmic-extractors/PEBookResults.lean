module

public import PEBookReports
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Algebra.Polynomial.Div

/-! # Statements in order of appearance

The names below index the definitions by printed result. The two estimates of a
threshold have the same status throughout. All exponents named A are chosen
before the input lengths and source laws.
-/

public section
noncomputable section

open scoped PolylogExtractors.Numerals

namespace PolylogExtractors.Paper

open Classical Finset

/-- Exact lengths for both problems, including every half-integral boundary. -/
@[expose] def length : Prop :=
  ∃ A, 1 ≤ A ∧ Maximum.Longest A ∧ Maximum.Impossible ∧ Maximum.Ordinary A ∧ JointCells.Curve A

/-- At error one quarter the disclosed threshold can decide the last bit. -/
@[expose] def quarter : Prop :=
  ∀ n ρ : ℕ, 3 ≤ n →
    (∃ F : Word n → Word (n-1),
      Highest.secure ⟨n,n-1,n,0,ρ⟩ .sum (1/4) (fun z => F z.1)) ∧
    ∀ (m : ℕ) (F : Word n → Word m),
      Highest.secure ⟨n,n-1,n-1,0,ρ⟩ .sum (1/4) (fun z => F z.1) → m ≤ n-2

/-- One evaluator gives both ordinary sum extraction and affine extraction. -/
@[expose] def affineSource : Prop :=
  ∃ A C : ℕ, 1 ≤ A ∧ 1 ≤ C ∧
    Construct (fun i : Maximum.Cases A C .sum => i.val.n)
      (fun i => i.val.length .sum i.val.r)
      (fun i => i.val.data) (fun i F =>
        let p := i.val
        p.u+p.r+24 ≤ p.small ∧ Maximum.withError p .sum F ∧
        ∀ (s : Finset (Word p.n)) (V : Submodule (ZMod 2) (Word p.n)) (a : Word p.n),
          (∀ x, x ∈ s ↔ x - a ∈ V) → 2^p.k₁ ≤ s.card → 2^p.k₂ ≤ s.card →
          ∀ ε : ℝ, 0 ≤ ε → (2:ℝ)^(p.r+2)*ε^2 = 1 →
          ∀ T : Word (p.length .sum p.r) → ℝ, (∀ z, 0 ≤ T z ∧ T z ≤ 1) →
          (∑ x, flat s x * T (F (x,0))) - avg T ≤ ε)

/-- Observation levels at the default error. -/
@[expose] def observed : Prop :=
  ∀ {n u v : ℕ} {A : Word n → Word n → Word u} (_ : Allowed A v),
    Observed A (32*(v+1))

/-- Every event of a path of adaptively chosen questions. -/
@[expose] def adaptive : Prop :=
  ∀ {n u v : ℕ} (a : Word u → Fin u → Word n → Word n → Prop) (A : Word n → Word n → Word u)
    (_ : ∀ i j, Low (fun x y => sign (a i j x y)) v)
    (_ : ∀ i x y, A x y = i ↔ ∀ j, a i j x y) (B : Word u → Word u),
    Observed (fun x y => B (A x y)) (332*(v+1))

open Question in
/-- Arbitrary recodings of transcripts with rectangular fibers. -/
@[expose] def protocol : Prop :=
  ∀ {n u : ℕ} {A : Word n → Word n → Word u} (_ : Fibres A) (B : Word u → Word u),
    Observed (fun x y => B (A x y)) 0

open Question in
/-- Ordinary complex rank of any transcript event. -/
@[expose] def eventRank : Prop :=
  ∀ {n u : ℕ} {A : Word n → Word n → Word u} (_ : Fibres A) (P : Word u → Prop),
    (Matrix.of fun x y => (sign (P (A x y)) : ℂ)).rank ≤ 2^u

/-- Testing membership in a joint affine subspace. -/
@[expose] def affineTest : Prop :=
  ∀ {n : ℕ} (H : Submodule (ZMod 2) (Word n × Word n)) (p : Word n × Word n),
    EntryRank (fun x y => sign ((x,y)-p ∈ H)) 4 (1/4)

/-- Rank bound for computations on rectangles and comparisons. -/
@[expose] def circuitRank : Prop :=
  Question.Circuits

/-- Finite minimax error and the limit with simultaneous growth of the parameters. -/
@[expose] def profile : Prop :=
  ∃ A, 1 ≤ A ∧ JointCells.ErrorProfileAt A

open JointCells Real in
/-- Finite population correction, uniform in the number of observed values. -/
@[expose] def population : Prop :=
  ∀ (p : CellCase) (m : Mode),
    0 ≤ psi (2^p.u) (load p) - Profile p m ∧
      psi (2^p.u) (load p) - Profile p m ≤
        1/((2:ℝ)^(p.toContext.lack m)*√(load p))

/-- One observed bit and the location of the unequal optimum. -/
@[expose] def twoClasses : Prop :=
  OneBit

/-- A common exponent for the seed, moments, list sizes and converse bounds. -/
@[expose] def changes : Prop :=
  ∃ A, 1 ≤ A ∧ JointSeed A ∧ JointCells.Construction A ∧
    JointChanges.Construction A ∧ JointChanges.Bounds A

/-- One map resists prediction. A common sum map gives the two continuation bounds. -/
@[expose] def prediction : Prop :=
  ∃ A, 1 ≤ A ∧ Maximum.Ordinary A ∧ Harvest.Predictions A ∧ Harvest.Views A

open Maximum Harvest Harvest.Scale in
/-- Prediction by bounded-depth circuits with small descriptions. -/
@[expose] def hierarchy : Prop :=
  ∀ d a : ℕ, 1 ≤ d → 1 ≤ a →
    ∃ K C n₀ : ℕ, 1 ≤ K ∧ 1 ≤ C ∧
      (∀ n : ℕ, n₀ ≤ n → price C K * scale n ^ power d a ≤ n) ∧
      ∀ m : Mode,
        Construct (fun i : Instance d a K C => i.n)
          (fun i => i.goal.length m i.goal.r) (fun i => i.goal.data)
          (fun i F => withError i.goal m F ∧ Predicates i.goal m F ∧ CircuitBound d a i.goal m F)

/-- Both small-space sources and strongly read-once linear branching programs. -/
@[expose] def cut : Prop :=
  ∃ A, 1 ≤ A ∧ Harvest.Views A

open Harvest.Scale in
/-- Near-full length for the sequential source. -/
@[expose] def space : Prop :=
  cut ∧ ∀ {C n s K : ℕ} (A : ℕ) (_ : 1 ≤ C) (_ : 2 ≤ n) (_ : K ≤ n)
    (_ : cost C n ≤ K+1-2*delay n s (bits n)-cost C n),
    let k := K+1-2*delay n s (bits n)-cost C n
    Admit A C (view n k (cost C n) (bits n)) ∧
    k + cost C n + 2*delay n s (bits n) - 1 = K ∧
    K ≤ (k-(2*bits n+2)) + 2*s + (2*C+13)*scale n ^ 6

open Harvest.Scale in
/-- Size range against strongly read-once linear branching programs. -/
@[expose] def programs : Prop :=
  cut ∧ ∀ {C : ℕ} (A : ℕ) (_ : 1 ≤ C),
    ∃ n₀, ∀ n : ℕ, n₀ ≤ n →
      Admit A C (view n (cost C n) (cost C n) (bits n)) ∧
        (2:ℕ)^(n-2*cost C n-bits n-3) * 2^(cost C n+cost C n+bits n+3) ≤ 2^n

open Harvest.Scale in
/-- Constant-rate specialization with exponentially small error. -/
@[expose] def rate : Prop :=
  cut ∧ ∀ (A : ℕ) {C U : ℕ} (_ : 1 ≤ C) (_ : 1 ≤ U),
    ∃ q v n₀ : ℕ, 1 ≤ q ∧ 1 ≤ v ∧ ∀ n s K : ℕ, n₀ ≤ n → n ≤ U*(K-2*s) →
      let k := n/q
      let b := n/v
      Admit A C (view n k k b) ∧
        k+k+2*delay n s b-1 ≤ K ∧ b ≤ k-(2*b+2)

open Harvest.Scale in
/-- Error smaller than each prescribed inverse power. -/
@[expose] def negligible : Prop :=
  ∀ {n : ℕ} (d : ℕ) (_ : 2^d ≤ n),
    1/(2:ℝ)^bits n ≤ 1/(n:ℝ)^d

/-- The short seed with signs and changes. -/
@[expose] def seed : Prop :=
  ∃ A, 1 ≤ A ∧ JointSeed A

/-- Two strong seeded extractors, each linear in the source at every seed. -/
@[expose] def reads : Prop :=
  StaggeredReads

/-- A bound for a single slope. -/
@[expose] def slope : Prop :=
  OneSlope

/-- A pointwise rank bound and its distributional consequence for products. -/
@[expose] def product : Prop :=
  ∀ {n ρ P T h : ℕ} {F : Word n → Word n → ℝ} (_ : ProductTest F ρ P T) (_ : 1 ≤ P) (_ : T*P ≤ h),
    EntryRank F (2^(196*(ρ+1)*h)) (1/(2:ℝ)^h) ∧ Lift.Profile F h (196*(ρ+1))

open Lift Compression in
/-- Profiling the event that no changed sum is the original sum. -/
@[expose] def distinct : Prop :=
  ∀ {n r h : ℕ} (_ : r+1 ≤ h) (f g : Changes n r),
    Profile (fun x y => ind (PolylogExtractors.distinct f g x y)) h 16

/-- Advice that preserves a bounded weight. -/
@[expose] def advice : Prop :=
  WeightedAdvice

/-- The bound for two slopes. -/
@[expose] def separation : Prop :=
  SlopeSeparation

/-- Bounding intersections with a transformed graph. -/
@[expose] def alignment : Prop :=
  GraphAlignment

/-- Tagged products for distinct tags or repeated tags satisfying the address condition. -/
@[expose] def tags : Prop :=
  MaskTaggedProducts

/-- A projection selector with simultaneous guarantees. -/
@[expose] def selector : Prop :=
  JointProjectionSelector

/-- Dimension expansion over every field. -/
@[expose] def expansion : Prop :=
  Grid.DimensionExpansion

/-- An explicit list of directions and its extension to pairs. -/
@[expose] def directions : Prop :=
  LinearDirections ∧ Directions.PairDirections

open JointCells in
/-- Moment comparison for a fixed observed family. -/
@[expose] def moments : Prop :=
  ∀ {p : CellCase} {m : Mode} {q : Frame p m} {A : Obs p}
    (_ : q.Ready) (_ : 2*p.precision ≤ q.key.d) (_ : q.Fresh)
    (_ : Observed A p.ρ),
    Law p m A (q.hits A) q.keep

/-- The finite and Poisson optimization laws. -/
@[expose] def levels : Prop :=
  Bin.BothLaws

open Harvest.Parity in
/-- The parity obstruction for truncated moments. -/
@[expose] def parity : Prop :=
  ∀ {H : ℕ} (_ : 2 ≤ H) (_ : Even H),
    (∀ i, 0 ≤ oddLaw H i) ∧ (∑ i ∈ range (2*H+1), oddLaw H i) = 1 ∧
    (∑ i ∈ range (2*H+1), oddLaw H i * i) = H ∧
    (∀ j, j < 2*H → ∑ i ∈ range (2*H+1), oddLaw H i * (i:ℝ)^j =
      ∑ i ∈ range (2*H+1), Sampling.bin (2*H) (1/2) i * (i:ℝ)^j) ∧
    let e := conditionedLoss H / H - binLoss (2*H) H / H
    e = (↑(H-1).centralBinom:ℝ)/(H*2^(2*H)) ∧
      1 / (8*H*Real.sqrt H) ≤ e ∧ e ≤ 1 / (4*H*Real.sqrt H)

open Shortfall in
/-- Lower bound from observation of the first input. -/
@[expose] def lower : Prop :=
  ∀ {p : Context} {mode : Mode} {r : ℕ} (_ : p.k₁ ≤ p.n) (_ : p.k₂ ≤ p.n) (_ : p.u+r ≤ p.small)
    (F : Word p.n → Word p.n → Word (p.length mode r)),
    ∃ μ ν, ∃ f : Word p.n → Word p.u, Source μ p.k₁ ∧ Source ν p.k₂ ∧
      Observed (fun x (_ : Word p.n) => f x) p.ρ ∧
      phi (2^(p.lack mode+r)) (2^p.u) ((2:ℝ)^r) - 13*Real.sqrt ((2:ℝ)^r) *
        (2^p.u/(2:ℝ)^p.k₁ + if mode = .pair then 1/(2:ℝ)^p.k₂ else 0) ≤
        adv mode μ ν (fun x _ => f x) F

open Shortfall in
/-- The other order for pairs. -/
@[expose] def reverse : Prop :=
  ∀ {p : Context} {r : ℕ} (_ : p.k₁ ≤ p.n) (_ : p.k₂ ≤ p.n) (_ : p.u+r ≤ p.small)
    (F : Word p.n → Word p.n → Word (p.length .pair r)),
    ∃ μ ν, ∃ f : Word p.n → Word p.u, Source μ p.k₁ ∧ Source ν p.k₂ ∧
      Observed (fun (_ : Word p.n) y => f y) p.ρ ∧
      phi (2^(p.lack .pair+r)) (2^p.u) ((2:ℝ)^r) - 13*Real.sqrt ((2:ℝ)^r) *
        (2^p.u/(2:ℝ)^p.k₂ + 1/(2:ℝ)^p.k₁) ≤
        adv .pair μ ν (fun _ y => f y) F

/-- The recovery criterion at error one half. -/
@[expose] def half : Prop :=
  Recovery.Criterion

/-- Both output lengths, the common alphabet and the converse criteria. -/
@[expose] def rounding : Prop :=
  ∃ A, 1 ≤ A ∧ JointChanges.Construction A ∧ JointChanges.Bounds A

/-- Random labels on the reports. -/
@[expose] def labels : Prop :=
  RandomLabels

/-- Quantitative excess at the last bit. -/
@[expose] def margin : Prop :=
  ExcessMargin

/-- Weighted first and second moments of the centered count. -/
@[expose] def second : Prop :=
  Expanded.Experiment.SignedMoments

/-- Discrete slack at the last bit. -/
@[expose] def last : Prop :=
  JointChanges.LastBit

/-- The reserved-label comparison. -/
@[expose] def reserved : Prop :=
  ReservedLabels

/-- Extraction when disclosing the dense summand. -/
@[expose] def density : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1/2 → Density.Length γ ∧ Density.Curve γ

/-- Rational changes on the dense summand, in common field coordinates. -/
@[expose] def rational : Prop :=
  ∀ {γ : ℝ} {D : ℕ}, 0 < γ → γ < 1/2 → 1 ≤ D →
    Coordinates.construction γ D ∧ Coordinates.bounds γ D

/-- Test uniform Y, observations of X alone and changes sending Y to one common word. -/
@[expose] def column : Prop :=
  ∃ B : ℕ, 1 ≤ B ∧ ∀ v, Expanded.valid B v → ∀ l, ∀ F : Word v.n × Word v.n → Word l,
    Expanded.Protected v .sum F →
      l ≤ v.m+1 ∧ (v.first ∨ v.blocked ∨ v.onto .sum F → l ≤ v.m) ∧
        (v.t = 1 ∨ 2 ≤ v.b ∧ v.t ≤ 2^v.b → l ≤ v.m)

open Polynomial Dense.Weil in
/-- Cancellation for a rational function with a simple pole. -/
@[expose] def characterSum : Prop :=
  ∀ {F : Type} [Field F] [Fintype F] [CharP F 2] {ν j : ℕ}
    {P W : F[X]} {x : F} (_ : Fintype.card F = 2^ν) (_ : 1 ≤ j)
    (_ : P.natDegree ≤ j) (_ : W.natDegree ≤ j)
    (_ : rootMultiplicity x W = 1) (_ : eval x P ≠ 0)
    (u : F → ℝ) (_ : Weight u)
    (_ : ∀ z, eval z W ≠ 0 → u z = sign (tr ν (eval z P / eval z W) = 0)),
    |∑ z, u z| ≤ 86*(root ν:ℝ)*j

/-- Reversed disclosure and pairs, including the triple sum condition. -/
@[expose] def shifts : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1/4 → Density.Hash γ

open ChangeCurve in
/-- A single explicit family and the limiting error with reports. -/
@[expose] def curve : Prop :=
  ∃ (D : Mode → Case → Prop) (G : (m : Mode) → (p : Case) → p.Map),
      Uniform D G ∧ ∀ (t : ℕ) (Λ ε : ℝ), 0 < Λ → 0 < ε →
      ∃ B : ℕ, ∀ (p : Case) (mode : Mode), p.Valid → p.t = t → p.ratio = Λ →
        B*p.P^5*p.Q^4*(Nat.clog 2 p.P)^5 ≤ p.k →
          D mode p ∧ limitValue t Λ - ε ≤ p.optimum mode ∧
          p.protects mode (G mode p) (limitValue t Λ + ε)

open ChangeCurve in
/-- Exact rounding with reports at error one half. -/
@[expose] def extraBit : Prop :=
  ∃ (D : Mode → Case → Prop) (G : (b : Mode) → (p : Case) → p.Map),
      Uniform D G ∧ ∀ t : ℕ, 0 < t →
      ∃ B : ℕ, ∀ (p : Case) (m r : ℕ), p.Valid → p.t = t → r ≤ t →
        p.k = p.obs + m*(t+1)+r →
        B*p.P^5*p.Q^4*(Nat.clog 2 p.P)^5 ≤ p.k →
        ∀ b, Exact D G p (m + if t+2 ≤ 2^r then 1 else 0) b

open ChangeCurve in
/-- The one-half converse under the weaker linear cost. -/
@[expose] def exactHalf : Prop :=
  ∀ {t r : ℕ} (_ : 0 < t) (_ : r ≤ t),
    ∃ C : ℕ, ∀ (p : Case) (m : ℕ), p.Valid → p.t = t →
      p.k = p.obs + m*(t+1)+r → C*p.P ≤ p.k →
      ∀ mode F, p.protects mode F (1/2) → p.l ≤ m + if t+2 ≤ 2^r then 1 else 0

/-- An exact sampler with transcript, marker and matching converse. -/
@[expose] def coding : Prop :=
  ∃ A, 1 ≤ A ∧ JointSeed A ∧ SplitState.OneReport A

/-- One uniform algorithm in each model for every positive number of reports. -/
@[expose] def feedback : Prop :=
  ∃ A, 1 ≤ A ∧ JointSeed A ∧ SplitState.OneReport A ∧ SplitState.ManyExplicit A

/-- Limits on message length, communication and error for both models. -/
@[expose] def reportsBound : Prop :=
  SplitState.ManyConverse

/-- At zero communication the batch inequality also holds with copies for b ≥ 4. -/
@[expose] def oneToMany : Prop :=
  SplitState.OneToMany

/-- Exact sampling within each decoder fiber of a batch code uses 2n−m fair bits. -/
@[expose] def batch : Prop :=
  SplitState.RandomBatch

open SplitState in
/-- The communication and accuracy cost, even with no transcript. -/
@[expose] def reportCost : Prop :=
  ∀ (p : Params) (t : ℕ) (d : Bool), 1 ≤ t → 1 ≤ p.m → 2 ≤ p.b → p.ℓ ≤ p.n →
    ∀ (μ : Word p.m → WordPair p.n → ℝ) (D : Decoder p.n p.m),
      (∀ z, Source (μ z) 0) → (∀ z x, 0 < μ z x → D x = some z) →
      PrivateList p d t μ D →
      p.m+p.ℓ+2*p.b ≤ p.n+8 ∧
      (d = false → (t+1)*p.m+2*p.ℓ+2*p.b ≤ 2*p.n+t+11) ∧
      (d = true → t*p.m+p.ℓ+2*p.b ≤ p.n+t+7)

open SplitState in
/-- Every fixed fractional margin permits exponentially small error.
The encoder and decoder programs are independent of the chosen margin. -/
@[expose] def capacity : Prop :=
  reportCost ∧ ∃ A C : ℕ, 1 ≤ A ∧ 1 ≤ C ∧
    (∀ d : Bool,
      Family (fun i : ManyCases A C d => i.val.1) (fun i => i.val.1.args ++ [i.val.2])
        (fun i => ManyWorks i.val.1 d i.val.2)) ∧
    ∀ t q : ℕ, 1 ≤ t → 1 ≤ q → ∃ v N : ℕ, 1 ≤ v ∧
      ∀ p : Params, N ≤ p.n → 1 ≤ p.m → 1 ≤ p.b → v*p.b ≤ p.n →
        (∀ d : Bool,
          let a := if d then t else t/2+1
          p.n ≤ q*(p.n-(p.ℓ+a*p.m)) → ManyRoom A C d p t) ∧
        (p.n ≤ q*(2*p.n-((t+1)*p.m+2*p.ℓ)) →
          ∃ (E : Encoder p.n p.m (2*p.n-p.m)) (D : Decoder p.n p.m),
            ManyWorks p false t E D)

/-- Widths are computable on the public registers even when data follow. -/
@[expose] def evaluable {I : Type} (n m : I → ℕ) (args : I → List ℕ) : Prop :=
  ∀ {X : Type} (i : X → I) (tail : X → List ℕ),
    Program (fun x => n (i x)) (fun x => registers (args (i x) ++ tail x)) (fun x => m (i x)) ∧
    Bounded (fun x => n (i x)) (fun x => m (i x))

/-- The high marker distinguishes all finite words, including all-zero outputs. -/
@[expose] def widths : Prop :=
  (∀ {l : ℕ} (x : Word l),
    Nat.log 2 (2^l + number x) = l ∧ Place.word l (2^l + number x) = x) ∧
  (∀ {I : Type} {n m : I → ℕ} {args : I → List ℕ}
    {req : (i : I) → (Word (n i) × Word (n i) → Word (m i)) → Prop},
    Construct n m args req → evaluable n m args →
    Program n (fun i => registers (args i)) m ∧
    ∃ F : (i : I) → Word (n i) × Word (n i) → Word (m i),
      (∀ i, req i (F i)) ∧
      Program (fun z : Calls n => n z.1)
        (fun z => registers (args z.1 ++ [number z.2.1,number z.2.2]))
        (fun z => 2^(m z.1) + number (F z.1 z.2))) ∧
  (∀ {I : Type} (p : I → Maximum.Goal) (b : Mode),
    (∀ i, (p i).k₁ ≤ (p i).n ∧ (p i).k₂ ≤ (p i).n ∧
      (p i).u ≤ (p i).n ∧ (p i).r ≤ (p i).n) →
    evaluable (fun i => (p i).n) (fun i => (p i).optimalBits b (p i).r)
      (fun i => (p i).data)) ∧
  ∀ b : Mode, evaluable (fun i : Recovery.Feasible b => i.val.n)
    (fun i => i.val.available b + 1 - i.val.u)
    (fun i => [i.val.n,i.val.k₁,i.val.k₂,i.val.u])

/-- Width programs for the dense and rational instances, including the order of the blocks. -/
@[expose] def denseWidths : Prop :=
  (∀ (γ : ℝ) {C : ℕ}, 1 ≤ C → ∀ b : Mode,
    evaluable (fun i : Density.LengthCases γ C => i.val.n)
      (fun i => i.val.length .sum i.val.r) (fun i => i.val.data) ∧
    evaluable (fun i : Density.CurveCases γ C => i.val.n)
      (fun i => i.val.length .sum i.val.r) (fun i => i.val.args ++ [i.val.r,i.val.H]) ∧
    evaluable (fun i : Density.HashCases γ C => i.val.n)
      (fun i => i.val.rev.length b i.val.r) (fun i => i.val.args ++ [i.val.r])) ∧
  ∀ {I : Type} {C : ℕ}, 1 ≤ C → ∀ (p : I → ListCase),
    (∀ i, Expanded.valid C (p i)) → ∀ extra : Bool,
    evaluable (fun i => (p i).n) (fun i => (p i).m + extra.toNat) (fun i => (p i).args)

/-- The cut map has a public width even before reading the two inputs. -/
@[expose] def cutWidths : Prop :=
  ∀ {A C : ℕ}, (∀ i : Harvest.ViewCases A C, 2*i.val.b+3 ≤ i.val.k₁) →
    evaluable (fun i : Harvest.ViewCases A C => i.val.n)
      (fun i => i.val.k₁ - (2*i.val.b+2)) (fun i => i.val.args ++ [i.val.b])

end PolylogExtractors.Paper

namespace PolylogExtractors.Paper

open Polynomial Dense.Weil in
/-- Cancellation with arbitrary complex values of modulus at most one at the poles. -/
@[expose] def characterSumComplex : Prop :=
  ∀ {F : Type} [Field F] [Fintype F] [CharP F 2] {ν j : ℕ}
    {P W : F[X]} {x : F} (_ : Fintype.card F = 2^ν) (_ : 1 ≤ j)
    (_ : P.natDegree ≤ j) (_ : W.natDegree ≤ j)
    (_ : rootMultiplicity x W = 1) (_ : eval x P ≠ 0)
    (u : F → ℂ) (_ : ∀ z, ‖u z‖ ≤ 1)
    (_ : ∀ z, eval z W ≠ 0 → u z = (sign (tr ν (eval z P / eval z W) = 0) : ℂ)),
    ‖∑ z, u z‖ ≤ 86*(root ν:ℝ)*j

end PolylogExtractors.Paper

section CodingLimits

namespace PolylogExtractors.Paper

open Filter SplitState in
open scoped Topology in
/-- The limiting rate bound already holds at error at most one quarter.
The encoding law and decoder may vary with the state length. -/
@[expose] def capacityUpper : Prop :=
  ∀ (t : ℕ) (d : Bool) (ℓ m : ℕ → ℕ) (α R : ℝ), 1 ≤ t → α < 1 →
    Tendsto (fun n => (ℓ n : ℝ)/n) atTop (𝓝 α) →
    Tendsto (fun n => (m n : ℝ)/(2*(n : ℝ))) atTop (𝓝 R) →
    (∀ᶠ n : ℕ in atTop, 1 ≤ m n ∧
      ∃ (b : ℕ) (μ : Word (m n) → WordPair n → ℝ) (D : Decoder n (m n)),
        2 ≤ b ∧ (∀ z, Source (μ z) 0) ∧ (∀ z x, 0 < μ z x → D x = some z) ∧
        PrivateList ⟨n,m n,ℓ n,b⟩ d t μ D) →
    R ≤ (1-α)/((if d then 2*t else t+1 : ℕ) : ℝ)

end PolylogExtractors.Paper

open Filter
open scoped Topology

namespace PolylogExtractors.SplitState

/-- Round the message length down. Natural division rounds the precision down
with a fixed positive denominator, so the limiting error exponent is positive. -/
@[expose] def Achieves (ℓ : ℕ → ℕ) (R : ℝ) (goal : Params → Prop) : Prop :=
  let m := fun n : ℕ => ⌊2*R*(n:ℝ)⌋₊
  ∃ v : ℕ, 1 ≤ v ∧
    Tendsto (fun n => (m n : ℝ)/(2*(n:ℝ))) atTop (𝓝 R) ∧
    Tendsto (fun n : ℕ => ((n/v : ℕ):ℝ)/n) atTop (𝓝 (1/(v:ℝ))) ∧
    ∀ᶠ n in atTop, ℓ n ≤ n ∧ 1 ≤ m n ∧ 1 ≤ n/v ∧ goal ⟨n,m n,ℓ n,n/v⟩

end PolylogExtractors.SplitState

namespace PolylogExtractors.Paper

open SplitState

/-- The programs are fixed before the limiting rate and communication budget.
The three conclusions cover feedback, explicit batches and unrestricted batches. -/
@[expose] def achievableRates : Prop :=
  ∃ A C : ℕ, 1 ≤ A ∧ 1 ≤ C ∧
    (∀ d : Bool,
      Family (fun i : ManyCases A C d => i.val.1) (fun i => i.val.1.args ++ [i.val.2])
        (fun i => ManyWorks i.val.1 d i.val.2)) ∧
    ∀ t : ℕ, 1 ≤ t → ∀ (α : ℝ) (ℓ : ℕ → ℕ) (R : ℝ), α < 1 →
      Tendsto (fun n => (ℓ n : ℝ)/n) atTop (𝓝 α) → 0 < R →
      (R < (1-α)/(2*(t:ℝ)) → Achieves ℓ R (fun p => ManyRoom A C true p t)) ∧
      (R < (1-α)/(if t % 2 = 1 then (t:ℝ)+1 else (t:ℝ)+2) →
        Achieves ℓ R (fun p => ManyRoom A C false p t)) ∧
      (R < (1-α)/((t:ℝ)+1) → Achieves ℓ R (fun p =>
        ∃ (E : Encoder p.n p.m (2*p.n-p.m)) (D : Decoder p.n p.m), ManyWorks p false t E D))

end PolylogExtractors.Paper

end CodingLimits
