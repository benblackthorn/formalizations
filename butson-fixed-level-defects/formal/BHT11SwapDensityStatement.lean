module

public import BHT11LevelsStatement
public import BHT1TensorStatement
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

noncomputable section
namespace BHT11SwapDensity
open BHT1TensorStatement
open Filter
open scoped Topology

variable {q : ℕ}

/-- Only the fibre at row index zero exchanges zero and one. -/
@[expose] def fibre (s : ZMod q) : Equiv.Perm (ZMod q) :=
  if s = 0 then Equiv.swap 0 1 else 1

/-- The seed of order q², with outer and inner indices on each axis. -/
@[expose] def seed (q : ℕ) (ζ : ℂ) : Matrix (ZMod q × ZMod q) (ZMod q × ZMod q) ℂ :=
  Matrix.of fun i j => ζ ^ (i.1 * j.1 + i.2 * fibre i.1 j.2).val

/-- The pullback reads Fourier coordinates in the order (s, δ, y, x). -/
@[expose] def step (u : (ZMod q)ˣ)
    (p : ZMod q × ZMod q × ZMod q × ZMod q) : ZMod q × ZMod q × ZMod q × ZMod q :=
  let (s, δ, y, x) := p
  let v := (↑(u⁻¹) : ZMod q)
  let r := s - v * δ
  let j := (fibre s).symm (fibre s y + v * x)
  (r, δ, j, (u : ZMod q) * (fibre r j - fibre r y))

/-- Column of the inverse partial Fourier transform in the physical phase coordinates. -/
@[expose] def column (ζ : ℂ) (p : ZMod q × ZMod q × ZMod q × ZMod q)
    (i : (ZMod q × ZMod q) × (ZMod q × ZMod q)) : ℂ :=
  let (s, δ, y, x) := p
  let ((r, a), (t, j)) := i
  if r = s ∧ j = y then ((q : ℂ)^2)⁻¹ * ζ ^ (a*x - δ*t).val else 0

variable [NeZero q]

/-- All generators act by pullback in one set of Fourier coordinates. -/
@[expose] def permutationModel (ζ : ℂ) (G : Subgroup (Ambient (ZMod q × ZMod q))) : Prop :=
  ∃ e : G →* Equiv.Perm (ZMod q × ZMod q × ZMod q × ZMod q), Function.Injective e ∧
    (∀ (g : G) (p : ZMod q × ZMod q × ZMod q × ZMod q),
      g.val.val.mulVec (column ζ p) = column ζ (e g p)) ∧
    ∀ u : (ZMod q)ˣ, ∃ g : G, g.val.val = direction (seed q ζ) u ∧
      ∀ p : (ZMod q × ZMod q × ZMod q × ZMod q), e g (step u p) = p

/-- The signed gap of the ordinary tensor power divided by the square of its order. -/
@[expose] def density (q : ℕ) [NeZero q] (ζ : ℂ) (r : ℕ) : ℝ :=
  (full Complex.ofRealHom (seed q ζ) r - full (Rat.castHom ℂ) (seed q ζ) r) /
    (((q : ℝ)^2)^r)^2

/-- Action, group order comparison and limiting gap for this root. -/
@[expose] def limitAt (q : ℕ) [NeZero q] (ζ : ℂ) : Prop :=
  let H := seed q ζ
  let G := joint q H
  let C := cyclic q H G
  let L := 1 / (Nat.card C : ℝ) - 1 / (Nat.card G : ℝ)
  permutationModel ζ G ∧ Finite ↥G ∧ Finite ↥C ∧ C < ⊤ ∧
    0 < L ∧ Tendsto (density q ζ) atTop (𝓝 L)

/-- One swap seed has the initial totient gap and positive limiting gap. -/
@[expose] def claim : Prop :=
  ∀ (q : ℕ) [NeZero q], ¬ BHT11Levels.exceptional q → ∀ ζ : ℂ, IsPrimitiveRoot ζ q →
    q.totient * (q.totient - 3) ≤ BHT11Amplify.gap (seed q ζ) ∧ limitAt q ζ

end BHT11SwapDensity
end
