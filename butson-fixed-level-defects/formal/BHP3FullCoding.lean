module

public import BHP3FullLetters
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Dimension.Constructions

public section

/- Individual gauge endomorphism entries and individual centered
coordinates are free; no quotient by transpose. -/
namespace BHP3Rect.Full
open Spectrum.Listed Paired

/-- Coordinate labels for an arbitrary gauge matrix and the inner parameters. -/
abbrev Names (α : Type) := (Marker × Marker) ⊕ α
/-- Coefficient arrays for the two diagonal blocks of a commuting endomorphism. -/
abbrev Canvas (α : Type) := Names α → ℂ

variable {α : Type}

/-- Recover the gauge matrix from the first summand of the parameter array. -/
@[expose] noncomputable def face (x : Canvas α) : Panel :=
  Matrix.of fun i j => x (.inl (i,j))

/-- Restrict the parameter array to the centered block. -/
@[expose] def innerPart (x : Canvas α) : α → ℂ := fun i => x (.inr i)

/-- Concatenate the gauge matrix entries and the inner coefficients. -/
@[expose] noncomputable def arrange (D : Panel) (y : α → ℂ) : Canvas α :=
  Sum.elim (fun p => D p.1 p.2) y

/-- Assemble both blocks linearly from their joint parameter array. -/
@[expose] noncomputable def bindBlocks (S : (α → ℂ) →ₗ[ℂ] RowMap) :
    Canvas α →ₗ[ℂ] (Screen →ₗ[ℂ] Screen) where
  toFun x := board (face x) (S (innerPart x))
  map_add' x y := by
    change board (face x + face y) (S (innerPart x + innerPart y)) =
      board (face x) (S (innerPart x)) + board (face y) (S (innerPart y))
    rw [map_add,board_add]
  map_smul' c x := by
    change board (c • face x) (S (c • innerPart x)) =
      c • board (face x) (S (innerPart x))
    rw [map_smul,board_scale]

theorem read_blocks (S : (α → ℂ) →ₗ[ℂ] RowMap) (x : Canvas α) :
    bindBlocks S x = board (face x) (S (innerPart x)) := rfl

theorem bind_injective {S : (α → ℂ) →ₗ[ℂ] RowMap} (hi : Function.Injective S) :
    Function.Injective (bindBlocks S) := by
  intro x y h
  rw [read_blocks,read_blocks] at h
  have e := board_injective h
  funext a
  rcases a with (⟨i,j⟩|k)
  · exact congrArg (fun D : Panel => D i j) e.1
  · exact congrFun (hi e.2) k

theorem canvas_dim [Fintype α] :
    Module.finrank ℂ (Canvas α) = 19*19 + Fintype.card α := by
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_sum,Fintype.card_prod,marker_card]

end BHP3Rect.Full
