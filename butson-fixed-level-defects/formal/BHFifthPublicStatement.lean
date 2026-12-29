module

public import ButsonQuinticPrinted
public import BHT11FifthGapStatement
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.SetTheory.Cardinal.Finite

/-! Finite quintic formulas in the printed row convention. The joint image
is taken over all words of nonzero field elements, with the rightmost
element acting first. Both the counts and the moments use distinct maps. -/

public section

namespace Butson.Fifth.Public

open Quintic Equiv Filter
open scoped Topology ComplexConjugate Classical

noncomputable section

local notation "Mode" => F × F × F × F

/-- One update of the four coupled mode coordinates with twisting unit u. -/
@[expose] def step (π : Profile) (u : Fˣ) (x : Mode) : Mode :=
  let t := (π x.2.1).symm (π x.2.1 x.1 - u.inv * x.2.2.2)
  let k := x.2.1 - u.inv * x.2.2.1
  (t, k, x.2.2.1, u.val * (π k x.1 - π k t))

/-- The complete set of joint actions, with the empty word included. -/
@[expose] def actions (π : Profile) : Set (Mode → Mode) :=
  Set.range fun w : List Fˣ => fun x => w.foldr (step π) x

/-- Number of distinct powers of the identity twist. -/
@[expose] def order (π : Profile) : ℕ :=
  Nat.card ↥(Set.range fun n : ℕ => (step π 1)^[n])

/-- Number of fixed modes of a map. -/
@[expose] def fixedCount (f : Mode → Mode) : ℕ := Nat.card {x : Mode // f x = x}

/-- Sum of powered fixed point counts for all distinct joint actions of J. -/
@[expose] def jointMoment (r : ℕ) : ℝ :=
  ∑ g : ↥(actions J), (fixedCount g.val : ℝ) ^ r

/-- Number of modes in cycles of length k. -/
@[expose] def periodic (k : ℕ) : ℕ :=
  Nat.card {x : Mode // Function.minimalPeriod (step J 1) x = k}

/-- Cycle multiplicities and all fixed point counts for the ten rotations. -/
@[expose] def CyclicProfile : Prop :=
  periodic 1 = 25 ∧ periodic 5 = 5 * 56 ∧ periodic 10 = 10 * 32 ∧
  (∀ x : Mode, Function.minimalPeriod (step J 1) x ∈ ({1, 5, 10} : Set ℕ)) ∧
  ∀ n : ℕ, fixedCount ((step J 1)^[n]) = if 10 ∣ n then 625 else if 5 ∣ n then 305 else 25

/-- Full and dephased moments, with real subtraction including the empty tensor. -/
@[expose] def PowerMoments : Prop :=
  (∀ r : ℕ, R J r = (625 ^ r + 305 ^ r + 8 * 25 ^ r) / 10 ∧
    S J r = jointMoment r / 6635520 ∧
    ∀ o : Fin r → Index,
      R' J r o = (625 ^ r + 305 ^ r - 12 * 25 ^ r) / 10 + 1 ∧
      S' J r o = jointMoment r / 6635520 - (2 * 25 ^ r - 1)) ∧
  R J 1 = 113 ∧ S J 1 = 89 ∧ R J 2 = 48865 ∧ S J 2 = 24625

/-- The zeroth output permutation is the identity and each output fixes 0 and 1. -/
@[expose] def normalized (π : Profile) : Prop :=
  π 0 = Equiv.refl F ∧ ∀ k, π k 0 = 0 ∧ π k 1 = 1

/-- Number of labelled arrangements attaining a given pair of full defects. -/
@[expose] def frequency (e j : ℕ) : ℕ :=
  Nat.card {π : Subtype normalized // R π.val 1 = e ∧ S π.val 1 = j}

/-- Exact distribution on normalized seeds and maximum gap on all profiles. -/
@[expose] def Distribution : Prop :=
  Nat.card (Subtype normalized) = 1296 ∧
  frequency 77 69 = 400 ∧ frequency 81 69 = 620 ∧ frequency 85 69 = 200 ∧
  frequency 89 69 = 50 ∧ frequency 113 89 = 25 ∧ frequency 145 145 = 1 ∧
  R J 1 - S J 1 = 24 ∧ ∀ π : Profile, 0 ≤ R π 1 - S π 1 ∧ R π 1 - S π 1 ≤ 24

/-- Orders five and ten and the lower bound in the remaining cases. -/
@[expose] def OrderCases : Prop :=
  Nat.card {π : Subtype normalized // order π.val = 5} = 1 ∧
  Nat.card {π : Subtype normalized // order π.val = 10} = 25 ∧
  ∀ π : Subtype normalized, (order π.val = 5 ∧ π.val = fun _ => Equiv.refl F) ∨
    (order π.val = 10 ∧ ∃ k : F, ∃ σ : Perm F,
      ¬affine (π.val k) σ ∧ ∀ i, i ≠ k → π.val i = σ) ∨ 40 ≤ order π.val

/-- A nonaffine permutation of the five residues. -/
@[expose] def nonaffine (σ : Perm F) : Prop := ¬affine σ (Equiv.refl F)

/-- The hundred nonaffine permutations are exactly the double orbit of the swap. -/
@[expose] def DoubleOrbit : Prop :=
  Nat.card (Subtype nonaffine) = 100 ∧
  ∀ σ : Perm F, nonaffine σ ↔
    ∃ a b c d : F, a ≠ 0 ∧ c ≠ 0 ∧ ∀ x, σ x = a * swap 0 1 (c * x + d) + b

/-- The inversion seed has the transposition of 2 and 3 in block one. -/
@[expose] def inverseSeed : Profile :=
  Function.update (fun _ => Equiv.refl F) 1 (swap 2 3)

/-- The exact row phase and common inner column translation between the two seeds. -/
@[expose] def InversionChange : Prop :=
  (∀ x : F, inverseSeed 1 x = x⁻¹) ∧
  ∀ s a t y : F, matrix inverseSeed (s, a) (t, y) =
    ZMod.stdAddChar (a * 2) * matrix J (s, a) (t, y - 2)

/-- The two full ranks for the printed seed with r independent Fourier factors. -/
@[expose] def productRanks (π : Profile) (r : ℕ) : ℕ × ℕ :=
  (BHT11Amplify.full Complex.ofRealHom (BHT11FifthGap.board (matrix π) r),
    BHT11Amplify.full (Rat.castHom ℂ) (BHT11FifthGap.board (matrix π) r))

/-- Sharp normalized gap after adjoining Fourier factors and the limiting rational share. -/
@[expose] def FourierPartner : Prop :=
  (∀ (π : Profile) (r : ℕ),
    ((productRanks π r).1 : ℝ) - (productRanks π r).2 = (R π 1 - S π 1) * (5 ^ r) ^ 2 ∧
    625 * (((productRanks π r).1 : ℝ) - (productRanks π r).2) ≤ 24 * (25 * 5 ^ r) ^ 2) ∧
  ∀ π : Profile, π = J ∨ π = inverseSeed →
    (∀ r : ℕ, productRanks π r =
      (93 * (5 ^ r) ^ 2 + 20 * 5 ^ r, 69 * (5 ^ r) ^ 2 + 20 * 5 ^ r)) ∧
    Tendsto (fun r => ((productRanks π r).2 : ℝ) / (productRanks π r).1) atTop (𝓝 (23 / 31))

/-- Ordinary row and column equivalence in the printed coordinates. -/
@[expose] def equivalent (π τ : Profile) : Prop :=
  ∃ (r c : Perm Index) (a b : Index → ℂ),
    (∀ i, a i * conj (a i) = 1) ∧ (∀ j, b j * conj (b j) = 1) ∧
    ∀ i j, matrix τ i j = a i * b j * matrix π (r i) (c j)

/-- Explicit common input change and individual affine output changes. -/
@[expose] def Normalization : Prop :=
  ∀ π : Profile, ∃ ν : Subtype normalized, ∃ a : F → Fˣ, ∃ b : F → F,
    a 0 = 1 ∧ b 0 = 0 ∧
    (∀ i x, ν.val i x = (a i).val * π i ((π 0).symm x) + b i) ∧
    equivalent π ν.val ∧ order ν.val = order π ∧ R ν.val 1 = R π 1 ∧ S ν.val 1 = S π 1

/-- The two small cyclic orders characterize ordinary equivalence to the printed seeds. -/
@[expose] def PhysicalClasses : Prop :=
  ∀ π : Profile,
    (order π = 5 ↔ equivalent (fun _ => Equiv.refl F) π) ∧ (order π = 10 ↔ equivalent J π)

/-- Exact gap limit for J and a strict upper bound on the rest of the family. -/
@[expose] def RemainingDensity : Prop :=
  Tendsto (printedGap J) atTop (𝓝 (1 / 10 - 1 / 6635520)) ∧
  (1 / 40 : ℝ) < 1 / 10 - 1 / 6635520 ∧
  ∀ π : Profile, order π ≠ 10 → ∃ x : ℝ,
    Tendsto (printedGap π) atTop (𝓝 x) ∧ 0 ≤ x ∧ x ≤ 1 / 40

/-- A branch, a clock location, and a nonzero frequency. -/
abbrev Probe := Bool × F × {d : F // d ≠ 0}

/-- The two intercepts are 2 and 3. The original exceptional block is one. -/
@[expose] def address (x : Probe) : Mode :=
  let a : F := if x.1 then 2 else 3
  let j := x.2.1
  let d := x.2.2.val
  (a+j*d, j+1, 1, if j = 0 then J 1 (a+d) - J 1 a else d)

/-- The forty physical modes give a faithful permutation action of the full joint group. -/
@[expose] def FortyModes : Prop :=
  Nat.card Probe = 40 ∧ Function.Injective address ∧
  (∀ g ∈ actions J, ∃ σ : Perm Probe, ∀ x, g (address x) = address (σ x)) ∧
  (∀ f ∈ actions J, ∀ g ∈ actions J, (∀ x, f (address x) = g (address x)) → f = g) ∧
  Nat.card ↥(actions J) = 5 * 6 ^ 4 * 4 ^ 5 ∧ 5 * 6 ^ 4 * 4 ^ 5 = (6635520 : ℕ)

end

end Butson.Fifth.Public
