module

public import BHT11FifthGapStatement
public import BHP12ModelWords
public import BHP12TracePeak
public import Mathlib.Dynamics.PeriodicPts.Defs

/-! Quintic powers, normalized arrangements and the independent Fourier partner.
The profile records the actual permutation in each of the five row blocks. -/

public section

namespace Butson.Fifth

open Quintic DirectionLaw.Optimizer DirectionLaw.Exceptional.PowerTrace Equiv Filter
open scoped Topology

noncomputable section

/-- The order of a mode's orbit is its least positive return time. -/
@[expose] def periodCount (k : ℕ) : ℕ :=
  Nat.card {z : Address // Function.minimalPeriod (turn J) z = k}

/-- Numbers of modes in the three cycle lengths and hits of every cyclic element. -/
@[expose] def CyclicProfile : Prop :=
  periodCount 1 = 25 ∧ periodCount 5 = 5 * 56 ∧ periodCount 10 = 10 * 32 ∧
  (∀ z : Address, Function.minimalPeriod (turn J) z ∈ ({1, 5, 10} : Set ℕ)) ∧
  ∀ n : ℕ, hits ((turn J)^[n]) = if 10 ∣ n then 625 else if 5 ∣ n then 305 else 25

/-- Exact moments of the printed powers and both marked dimensions at any common anchor. -/
@[expose] def PowerMoments : Prop :=
  (∀ r : ℕ, R J r = (625 ^ r + 305 ^ r + 8 * 25 ^ r) / 10 ∧
    S J r = mass (image J) r / 6635520 ∧
    ∀ o : Fin r → Index,
      R' J r o = (625 ^ r + 305 ^ r - 12 * 25 ^ r) / 10 + 1 ∧
      S' J r o = mass (image J) r / 6635520 - (2 * 25 ^ r - 1)) ∧
  R J 1 = 113 ∧ S J 1 = 89 ∧ R J 2 = 48865 ∧ S J 2 = 24625

/-- Block zero is the identity. Each block fixes both zero and one. -/
abbrev Normalized := {π : Profile //
  π 0 = Equiv.refl F ∧ ∀ k, π k 0 = 0 ∧ π k 1 = 1}

/-- Number of labelled normalized arrangements with the prescribed two full defects. -/
@[expose] def frequency (e j : ℕ) : ℕ :=
  Nat.card {π : Normalized // R π.val 1 = e ∧ S π.val 1 = j}

/-- The six rows of the distribution and attainment of the maximum among all profiles. -/
@[expose] def Distribution : Prop :=
  Nat.card Normalized = 1296 ∧
  frequency 77 69 = 400 ∧ frequency 81 69 = 620 ∧ frequency 85 69 = 200 ∧
  frequency 89 69 = 50 ∧ frequency 113 89 = 25 ∧ frequency 145 145 = 1 ∧
  R J 1 - S J 1 = 24 ∧ ∀ π : Profile, 0 ≤ R π 1 - S π 1 ∧ R π 1 - S π 1 ≤ 24

/-- The cyclic orders distinguish the constant, exceptional and remaining arrangements. -/
@[expose] def OrderCases : Prop :=
  Nat.card {π : Normalized // cyclic π.val = 5} = 1 ∧
  Nat.card {π : Normalized // cyclic π.val = 10} = 25 ∧
  ∀ π : Normalized, (cyclic π.val = 5 ∧ π.val = plain) ∨
    (cyclic π.val = 10 ∧ ∃ k : F, ∃ σ : Perm F,
      ¬affine (π.val k) σ ∧ ∀ i, i ≠ k → π.val i = σ) ∨ 40 ≤ cyclic π.val

/-- The double affine orbit of the swap is exactly the hundred nonaffine permutations. -/
@[expose] def DoubleOrbit : Prop :=
  Nat.card {σ : Perm F // ¬affine σ (Equiv.refl F)} = 100 ∧
  ∀ σ : Perm F, ¬affine σ (Equiv.refl F) ↔
    ∃ a b c d : F, a ≠ 0 ∧ c ≠ 0 ∧ ∀ x, σ x = a * swap 0 1 (c * x + d) + b

/-- The permutation swapping two and three occurs in block one only. -/
@[expose] def inversion : Profile := fun s =>
  if s = 1 then swap 2 3 else Equiv.refl F

/-- Reindex the inner columns by a translation and restore the row phases. -/
@[expose] def InversionChange : Prop :=
  (∀ x : F, inversion 1 x = x⁻¹) ∧
  ∀ s a t y : F, matrix inversion (s, a) (t, y) =
    ZMod.stdAddChar (a * 2) * matrix J (s, a) (t, y - 2)

/-- Full defects after adjoining one quintic Fourier factor per word coordinate. -/
@[expose] def inflated (π : Profile) (r : ℕ) : ℕ × ℕ :=
  let H := BHT11FifthGap.board (matrix π) r
  (BHT11Amplify.full Complex.ofRealHom H, BHT11Amplify.full (Rat.castHom ℂ) H)

/-- The maximal normalized gap at every height and the limiting share for either seed. -/
@[expose] def FourierPartner : Prop :=
  (∀ (π : Profile) (r : ℕ),
    ((inflated π r).1 : ℝ) - (inflated π r).2 = (R π 1 - S π 1) * (5 ^ r) ^ 2 ∧
    625 * (((inflated π r).1 : ℝ) - (inflated π r).2) ≤ 24 * (25 * 5 ^ r) ^ 2) ∧
  ∀ π : Profile, π = J ∨ π = inversion →
    (∀ r : ℕ, inflated π r =
      (93 * (5 ^ r) ^ 2 + 20 * 5 ^ r, 69 * (5 ^ r) ^ 2 + 20 * 5 ^ r)) ∧
    Tendsto (fun r => ((inflated π r).2 : ℝ) / (inflated π r).1) atTop (𝓝 (23 / 31))

end

end Butson.Fifth
