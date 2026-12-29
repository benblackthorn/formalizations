module

public import BHP2PhysicalSeries
import BHP2PackedLetters

public section

noncomputable section
namespace BHP2Finite.Series
open BHMain.Plant.Fourier
open Butson.TensorScale.Literal (pair)
open Butson.SheetMeasure.Moments (tensor)

variable {m : ℕ} [NeZero m] {ζ : ℂ} {u v : ZMod m}

/-- All positive heights of each chosen board have finite physical groups.
    Both limits use the actual ordered pair, height and mark on that board. -/
@[expose] def outcome (hz : IsPrimitiveRoot ζ m) : Prop :=
  ∃ P : Boards m,
    (∀ n, limited hz (H (P n) ζ) ∧
      ∀ r : ℕ, 0 < r → limited hz (tensor r (pair (H (P n) ζ)))) ∧
    ∀ a : Marks m, ratios ζ P a

theorem physical (hz : IsPrimitiveRoot ζ m) (uv : u*v = 1) (hu : u ≠ 1) (hn : u ≠ -1) :
    outcome hz := by
  obtain ⟨P, levels, small⟩ := family hz uv hu hn
  refine ⟨P, ?_, small⟩
  intro n
  obtain ⟨seed, powers⟩ := levels n
  refine ⟨seed, ?_⟩
  intro r hr
  obtain ⟨ht, hb, jointFinite, _⟩ := seed.2
  obtain ⟨bx, tx, least⟩ := powers r hr
  exact ⟨least, tx, bx, at_power (H (P n) ζ) hz ht hb r tx bx jointFinite⟩

end BHP2Finite.Series
