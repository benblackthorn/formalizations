module

public import Order25Profile00001FlatReader
public import Order25ProfileOrdinaryFibre
public import Order25ProfileRawMatrix
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/-! Evaluate a profile’s orbit average from checked stabilizer elements and ranks. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster

open LegendrePairs.Order25.Lines.Orbit (Gamma Stable mass)
open LegendrePairs.Order25.Lines.Orbit.Pointed (Stabilizer local_average_indexed OrdinaryFibre)
open Order25.RowIncidence.Geometry (Labels read)
open Order25.RowIncidence.Geometry.CountAct.Physical (matrixAt mass_matrixAt)
open Order25.RowIncidence.Schur (rank_of_checked)
open scoped BigOperators
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- Five row images and the slope and offset of an affine change of fibre. -/
structure LocalActorAddress where
  /-- The images of the five row labels in increasing residue order. -/
  rowMap : Fin 5 → F
  /-- The slope in the affine change of the fibre coordinate. -/
  multiplier : F
  /-- The constant term in the affine change of the fibre coordinate. -/
  offset : F

/-- All five row images and both affine parameters agree with the group element. -/
@[expose] def LocalActorAddress.Agrees (t : LocalActorAddress) (g : Gamma) : Prop :=
  (∀ j : Fin 5, t.rowMap j = g.1 (j.val : F)) ∧
  t.multiplier = g.2.1.val ∧ t.offset = g.2.2

/-- The combined matrix of the gauge generators and the coordinate pullback minus identity. -/
@[expose] def LocalActorAddress.matrix (t : LocalActorAddress) (L : Labels) :
    Matrix (Fin 25) (Fin 45) F :=
  matrixAt (read L) (fun s => t.rowMap ⟨s.val,ZMod.val_lt s⟩) t.multiplier t.offset

theorem LocalActorAddress.matrix_eq {t : LocalActorAddress} {g : Gamma}
    (h : t.Agrees g) (L : Labels) :
    t.matrix L = matrixAt (read L) g.1 g.2.1.val g.2.2 := by
  have hr : (fun s : F => t.rowMap ⟨s.val,ZMod.val_lt s⟩) = (fun s => g.1 s) := by
    funext s
    have e := h.1 ⟨s.val,ZMod.val_lt s⟩
    rw [ZMod.natCast_zmod_val] at e
    exact e
  simp only [LocalActorAddress.matrix,hr,h.2.1,h.2.2]

/-- A certificate for one stabilizer element on the normalized fibre. The pivot list indexes
the steps used to check the rank. -/
structure CheckedProfileTicket (L : Labels) (g : Stabilizer L)
    (ordered : List (Fin 25 × Fin 45 × F)) where
  /-- The row images and affine fibre map used to construct the matrix. -/
  address : LocalActorAddress
  agrees : address.Agrees g.val
  /-- The successive pivots with the nonzero residual rows of the Schur reductions. -/
  stages : List FlatStep
  pivots : stages.map FlatStep.pivot = ordered
  checks : FlatChecked (address.matrix L) stages

theorem CheckedProfileTicket.rank {L : Labels} {g : Stabilizer L}
    {p : List (Fin 25 × Fin 45 × F)} (t : CheckedProfileTicket L g p) :
    (matrixAt (read L) g.val.1 g.val.2.1.val g.val.2.2).rank = p.length := by
  have a := rank_of_checked _ _ (flat_sound _ _ t.checks)
  have b := congrArg List.length t.pivots
  rw [List.length_map] at a b
  rw [← LocalActorAddress.matrix_eq t.agrees L]
  exact a.trans b

theorem CheckedProfileTicket.weight {L : Labels} {g : Stabilizer L}
    {p : List (Fin 25 × Fin 45 × F)} (t : CheckedProfileTicket L g p) :
    mass g.val L = 5^(25-p.length) := by
  rw [mass_matrixAt _ _ g.property,t.rank]

/-- Compute the local sum from the stabilizer equivalence and the checked elimination
certificates. -/
theorem checked_profile_average {m : ℕ} (L : Labels)
    (e : Stabilizer L ≃ Fin m) (p : Fin m → List (Fin 25 × Fin 45 × F))
    (tickets : ∀ i, CheckedProfileTicket L (e.symm i) (p i)) :
    (∑ i : Fin m, (5:ℕ)^(25-(p i).length)) =
      m * Nat.card (OrdinaryFibre (read L)) := by
  have h := local_average_indexed L e
  have w (i : Fin m) : mass (e.symm i).val L = 5^(25-(p i).length) := (tickets i).weight
  simpa only [w] using h

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster
end
