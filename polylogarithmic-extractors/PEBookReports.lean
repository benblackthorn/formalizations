module

public import PEBook

/-! # Reports and simulators for split-state codes -/

public section
noncomputable section

open scoped PolylogExtractors.Numerals

section PECodecReports

open Classical Finset

namespace PolylogExtractors.SplitState

/-- A report distinguishes unchanged states, decoder rejection and a decoded message. -/
abbrev Report (m : ℕ) := Option (Option (Word m))

/-- Separate transformations of the two original n-bit states. -/
abbrev LocalMaps (n : ℕ) := (Word n → Word n) × (Word n → Word n)

/-- Chooses both changes from the transcript, request index and earlier reports. -/
abbrev Request (n m ℓ : ℕ) := WordPair ℓ → (i : ℕ) → (Fin i → Report m) → LocalMaps n

variable {n m ℓ : ℕ}

/-- The marker is used only if neither change has altered its state. -/
@[expose] def report (D : Decoder n m) (f : LocalMaps n) (s : WordPair n) : Report m :=
  let z := (f.1 s.1,f.2 s.2)
  if z = s then none else some (D z)

/-- The most recent report comes first, including in the history seen
by the next request. All changes use the original states. -/
@[expose] def history (D : Decoder n m) (F : Request n m ℓ)
    (w : WordPair ℓ) (s : WordPair n) : (i : ℕ) → Fin i → Report m
  | 0 => Fin.elim0
  | t+1 =>
    let h := history D F w s t
    Fin.cons (report D (F w t h) s) h

/-- In a batch, only the number of earlier reports is available. -/
@[expose] def Permitted (feedback : Bool) (F : Request n m ℓ) : Prop :=
  feedback = true ∨ ∀ w t h g, F w t h = F w t g

/-- The messagewise comparison allows arbitrary encoding laws here. -/
@[expose] def PrivateList (p : Params) (feedback : Bool) (t : ℕ)
    (μ : Word p.m → WordPair p.n → ℝ) (D : Decoder p.n p.m) :=
  ∀ (L : WordPair p.n → WordPair p.ℓ), Protocol p.ℓ p.ℓ L →
    ∀ (F : Request p.n p.m p.ℓ), Permitted feedback F → ∀ z,
      let W := fun s => (L s,history D F (L s) s t)
      tv (marginalLaw (μ z) W) (marginalLaw (independent p.n) W) ≤ 1/(2:ℝ)^p.b

/-- Exact sampling and comparison on every message. -/
@[expose] def ManyWorks (p : Params) (feedback : Bool) (t : ℕ)
    {a : ℕ} (E : Encoder p.n p.m a) (D : Decoder p.n p.m) :=
  (∀ z r, D (E z r) = some z) ∧
  (∀ z s, marginalLaw (fair a) (E z) s =
    if D s = some z then 1/(Nat.card {x : WordPair p.n // D x = some z} : ℝ) else 0) ∧
  PrivateList p feedback t (fun z => marginalLaw (fair a) (E z)) D

end PolylogExtractors.SplitState

end PECodecReports

section PECodecBatch

open Classical Finset

namespace PolylogExtractors.SplitState

/-- The available slack and the two alternative bounds on it. -/
@[expose] def ManyRoom (A C : ℕ) (feedback : Bool) (p : Params) (t : ℕ) :=
  let r := if feedback then t-1 else t/2
  let g := p.n - (p.ℓ + (r+1)*p.m)
  let cost := C*t*(p.b+scale p.n)
  1 ≤ p.m ∧ 1 ≤ p.b ∧ 1 ≤ t ∧ 0 < g ∧
    (cost * scale p.n ^ 4 ≤ g ∨ cost * (t*p.n)^A ≤ g*g^A)

/-- Code parameters and request counts satisfying the slack bound for this feedback model. -/
abbrev ManyCases (A C : ℕ) (feedback : Bool) :=
  {i : Params × ℕ // ManyRoom A C feedback i.1 i.2}

/-- One code algorithm per model, with the number of requests as an input. -/
@[expose] def ManyExplicit (A : ℕ) :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ feedback : Bool,
    Family (fun i : ManyCases A C feedback => i.val.1) (fun i => i.val.1.args ++ [i.val.2])
      (fun i => ManyWorks i.val.1 feedback i.val.2)

/-- The first marker tests any event on one share, even in a batch of length one. -/
@[expose] def MarkerBound :=
  ∀ (p : Params) (t : ℕ) (d : Bool), 2 ≤ p.b → 1 ≤ t →
    ∀ (μ : Word p.m → WordPair p.n → ℝ) (D : Decoder p.n p.m),
      (∀ z, Source (μ z) 0) → (∀ z s, 0 < μ z s → D s = some z) →
      PrivateList p d t μ D → p.m ≤ p.n

/-- No computational or randomness restriction in either converse. -/
@[expose] def ManyConverse :=
  MarkerBound ∧
  ∀ (p : Params) (t : ℕ), 2 ≤ p.m → 2 ≤ p.b → 2 ≤ t →
    ∀ (μ : Word p.m → WordPair p.n → ℝ) (D : Decoder p.n p.m),
      (∀ z, Source (μ z) 0) →
      (∀ z s, 0 < μ z s → D s = some z) →
      (PrivateList p false t μ D → (t+1)*(p.m-1)+2*p.ℓ+2*p.b ≤ 2*p.n+8) ∧
      (PrivateList p true t μ D → t*p.m+p.ℓ+2*p.b ≤ p.n+t+7)

/-- An explicit additive allowance for a batch of t reports. -/
@[expose] def batchSlack (t : ℕ) :=
  Nat.clog 2 (8*(2*t+1)^2*(2^t+4*t+7)+1)

/-- Sampling uniformly within each decoder fiber uses exactly 2n−m fair bits.
No bound on evaluation time is imposed. -/
@[expose] def RandomBatch :=
  ∀ t : ℕ, 1 ≤ t → ∀ p : Params, 1 ≤ p.n → 1 ≤ p.m → 1 ≤ p.b →
    (t+1)*p.m+2*p.ℓ+2*p.b+batchSlack t ≤ 2*p.n →
    p.m+p.ℓ+2*p.b+Nat.clog 2 (2*p.n)+batchSlack t ≤ p.n →
    ∃ (E : Encoder p.n p.m (2*p.n-p.m)) (D : Decoder p.n p.m), ManyWorks p false t E D

end PolylogExtractors.SplitState

end PECodecBatch

section PECopySymbolStatement

open Classical Finset
namespace PolylogExtractors.SplitState

variable {n m t : ℕ}

/-- Apply each pair of local maps to the original pair of states. -/
@[expose] def decodedList (D : WordPair n → Word m) (F : Fin t → LocalMaps n)
    (s : WordPair n) (i : Fin t) : Word m :=
  D ((F i).1 s.1, (F i).2 s.2)

/-- A simulator may output a literal symbol or request a copy of the input. -/
@[expose] def substitute (z : Word m) (u : Fin t → Option (Word m)) (i : Fin t) : Word m :=
  (u i).getD z

/-- The simulator may depend on the list of maps, but must serve every message. -/
@[expose] def CopySymbols (t : ℕ) (μ : Word m → WordPair n → ℝ) (D : WordPair n → Word m)
    (ε : ℝ) :=
  ∀ F : Fin t → LocalMaps n, ∃ ρ : (Fin t → Option (Word m)) → ℝ,
    Source ρ 0 ∧ ∀ z, tv (marginalLaw (μ z) (decodedList D F))
      (marginalLaw ρ (substitute z)) ≤ ε

/-- At zero communication, the marker comparison implies the usual simulation
guarantee after choosing a fixed value for rejection. The converse permits
arbitrary simulation laws and arbitrary correct encoding laws. -/
@[expose] def OneToMany :=
  (∀ (n m t b : ℕ) (μ : Word m → WordPair n → ℝ) (D : Decoder n m),
    (∀ z, Source (μ z) 0) → (∀ z s, 0 < μ z s → D s = some z) →
    PrivateList ⟨n,m,0,b⟩ false t μ D →
    ∀ r : Word m, CopySymbols t μ (fun s => (D s).getD r) (1/(2:ℝ)^b)) ∧
  (∀ (n m t b : ℕ), 2 ≤ m → 2 ≤ t → 4 ≤ b →
    ∀ (μ : Word m → WordPair n → ℝ) (D : WordPair n → Word m),
    (∀ z, Source (μ z) 0) → (∀ z s, 0 < μ z s → D s = z) →
    CopySymbols t μ D (1/(2:ℝ)^b) → (t+1)*(m-1)+2*b ≤ 2*n+8)

end PolylogExtractors.SplitState

end PECopySymbolStatement
