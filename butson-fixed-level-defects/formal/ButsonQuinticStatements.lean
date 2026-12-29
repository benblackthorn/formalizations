module

public import BHT4DisplayBoard
public import BHFixedLevelStatements
public import ButsonFifthStatements

/-! Ordinary powers of the block matrix at five, in the original positive phase convention. -/

public section

open scoped Butson.DisplayNumerals

namespace Butson.Quintic

open Filter
open scoped Topology
open Butson.FixedLevelStatement (defect primed)
open Butson.FifthInflation (ordinary)

/-- Residues modulo five indexing the two factors of the block construction. -/
abbrev F := Butson.OrderedFive.Display.Key
/-- A pair of residues labels one of the 25 rows or columns. -/
abbrev Index := F × F
/-- One permutation of the five inner coordinates for each outer row. -/
abbrev Profile := F → Equiv.Perm F

/-- Each outer row uses one permutation, which may move zero. -/
@[expose] noncomputable def matrix (P : Profile) : Matrix Index Index ℂ :=
  fun i j => ZMod.stdAddChar (i.1 * j.1 + i.2 * P i.1 j.2)

/-- The exceptional block is one, not zero. -/
@[expose] def J : Profile := fun s =>
  if s = 1 then Equiv.swap 0 1 else Equiv.refl F

/-- Output affine equivalence, before choosing any normalization. -/
@[expose] def affine (p q : Equiv.Perm F) : Prop :=
  ∃ a b : F, a ≠ 0 ∧ ∀ y, p y = a * q y + b

/-- Full real defect of the literal ordinary power. -/
@[expose] noncomputable def R (P : Profile) (r : ℕ) : ℝ :=
  defect (algebraMap ℝ ℂ) (ordinary (matrix P) r)

/-- Full rational defect of the same matrix. -/
@[expose] noncomputable def S (P : Profile) (r : ℕ) : ℝ :=
  defect (algebraMap ℚ ℂ) (ordinary (matrix P) r)

/-- Real defect after fixing the row and column indexed by the word `o`. -/
@[expose] noncomputable def R' (P : Profile) (r : ℕ) (o : Fin r → Index) : ℝ :=
  primed (algebraMap ℝ ℂ) (ordinary (matrix P) r) o

/-- Rational defect with the same word `o` fixed on both axes. -/
@[expose] noncomputable def S' (P : Profile) (r : ℕ) (o : Fin r → Index) : ℝ :=
  primed (algebraMap ℚ ℂ) (ordinary (matrix P) r) o

end Butson.Quintic
