module

public import BHP12CoupledAtom
public import BHSecantCountsStatement

/-! Label the common Fourier modes in the order used by `Modes.on_atom`.
When the first frequency is nonzero, normalizing the block index by that
frequency makes the motion along ordinary blocks independent of it. -/

public section

namespace Butson.Secant.Orbit

open DirectionLaw DirectionLaw.Modes

noncomputable section

/-- Row site, block index, first frequency and second frequency. -/
abbrev State (p : ℕ) := ZMod p × ZMod p × ZMod p × ZMod p

variable {p : ℕ} [Fact p.Prime]

/-- The exceptional block has index zero. -/
@[expose] def blocks (π : Equiv.Perm (ZMod p)) : Family p :=
  fun l => if l = 0 then π else 1

/-- The mode sent forward by one physical twist. -/
@[expose] def step (F : Family p) (u : (ZMod p)ˣ) (x : State p) : State p :=
  let (t, l, h, d) := x
  (sendT F u t l d, sendL u l h, h, sendD F u t l h d)

/-- Fourier coefficients invariant under the chosen unit twists. -/
@[expose] def values (F : Family p) (U : Set (ZMod p)ˣ) : Submodule ℂ (State p → ℂ) where
  carrier := {f | ∀ u ∈ U, ∀ x, f (step F u x) = f x}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun hf hg u hu x => congrArg₂ (· + ·) (hf u hu x) (hg u hu x)
  smul_mem' := fun a _ hf u hu x => congrArg (fun z : ℂ => a • z) (hf u hu x)

variable (π : Equiv.Perm (ZMod p)) (U : Set (ZMod p)ˣ) (c : ZMod p)

/-- Frequency reached in block zero from an ordinary block. -/
@[expose] def entrance (u : (ZMod p)ˣ) (d : ZMod p) : ZMod p :=
  u.val * (π (c + u.inv * d) - π c)

/-- Frequency reached in an ordinary block from block zero. -/
@[expose] def leave (u : (ZMod p)ˣ) (n : ZMod p) : ZMod p :=
  u.val * (c - π.symm (π c - u.inv * n))

/-- After identifying the ordinary blocks, both orientations of an allowed edge
must agree with the exit from block zero at unit one. -/
@[expose] def Stable {L : Type} (f : ZMod p → L) : Prop :=
  ∀ u ∈ U, ∀ d,
    f (leave π c 1 (entrance π c u d)) = f d ∧
    f (leave π c 1 (entrance π c (-u) d)) = f d

/-- A surjective and complete description of connectivity on ordinary frequencies. -/
structure Code (L : Type) where
  /-- Class of a frequency at an ordinary block. -/
  label : ZMod p → L
  /-- Every label occurs. -/
  onto : Function.Surjective label
  /-- Each generating edge preserves the label. -/
  stable : Stable π U c label
  /-- All invariant functions factor through the label. -/
  connect : ∀ f : ZMod p → ℂ, Stable π U c f →
    ∀ d d', label d = label d' → f d = f d'

/-- Common dimension rule for the single twist and for all twists. -/
@[expose] def CodeRank : Prop :=
  ∀ {q : ℕ} [Fact q.Prime] {σ : Equiv.Perm (ZMod q)} {V : Set (ZMod q)ˣ},
    1 ∈ V → ∀ {L : ZMod q → Type} [∀ a, Finite (L a)],
    (∀ a, Code σ V a (L a)) →
      Module.finrank ℂ (values (blocks σ) V) =
        2 * q ^ 2 - q + (q - 1) * ∑ a, Nat.card (L a)

/-- All twists give one additional zero class and the secant cosets at each centre. -/
@[expose] def JointRank : Prop :=
  ∀ {q : ℕ} [Fact q.Prime] (σ : Equiv.Perm (ZMod q)),
    Module.finrank ℂ (values (blocks σ) Set.univ) = rationalCount σ

end

end Butson.Secant.Orbit
