module

public import RFT31CyclicStatement
public import RFT31OrbitStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NinthFibre

open BoundaryFibre CyclicFibre RigidTrace

/-- The time-zero normalization is performed after the reader action:
a shifted word need not itself start at zero. -/
noncomputable abbrev row (w : Word) (ξ : ℂ) (j : Time) :=
  ξ ^ (w j - w 0).val

/-- At every primitive ninth root the nonzero lag correlations add to minus two. -/
@[expose] def validAtRoots (x : Pair) : Prop :=
  ∀ (ξ : ℂ), IsPrimitiveRoot ξ 9 → ∀ h : Time, h ≠ 0 →
    autocorrelation (x false) ξ h + autocorrelation (x true) ξ h = -2

/-- Normalized torsion pair and finite fibre description for the chosen row. -/
@[expose] def fixedRow (x : Pair) (b : Bool) (ξ ω : ℂ) : Prop :=
  let a := row (x b) ξ
  let m := row (x (!b)) ξ
  let w := energy (x (!b)) ξ ω
  a 0 = 1 ∧ (∀ j, IsOfFinOrder (a j)) ∧ m ∈ torsionMates a ∧ full ω w ∧
    (∀ z, z ∈ mates a ↔ unitRow z ∧ z ∈ actual ω w) ∧
    (mates a).Finite ∧ (torsionMates a).Finite

/-- Fixed-row conclusion for both sides of every equivalent pair at all primitive roots. -/
@[expose] def fixedClass (x : Pair) : Prop :=
  ∀ y : Pair, ReaderSame x y → ∀ b : Bool, ∀ ξ ω : ℂ,
    IsPrimitiveRoot ξ 9 → IsPrimitiveRoot ω 26 → fixedRow y b ξ ω

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NinthFibre
