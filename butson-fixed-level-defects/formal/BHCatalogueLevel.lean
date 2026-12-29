module

public import BHCatalogueBalance

/-! In a dephased table an entry is itself a four-entry phase quotient.
The least alphabet therefore persists under arbitrary rephasing. -/

public section

namespace BHCatalogue

open BHPrintedPair.P8 (positive)
open Butson.SheetMeasure.CurveRows (attainable)

variable {e : Board} {d : ℕ}

/-- The indicated exponent is a common power for the raw entries. -/
theorem Level.powers (h : Level e d) (i j : I) : matrix e i j ^ d = 1 := by
  change (positive 8 ^ (e i j).val) ^ d = 1
  rw [← pow_mul, primitive.pow_eq_one_iff_dvd]
  rcases h with ⟨rfl, m, _⟩ | ⟨rfl, m, _⟩ | ⟨rfl, _⟩
  · have := m i j
    omega
  · have := m i j
    omega
  · exact dvd_mul_left 8 _

/-- The witness is an entry of exact order d, including either primitive
fourth root and all four choices of primitive eighth root. -/
theorem Level.witness (h : Level e d) : ∃ i j, IsPrimitiveRoot (matrix e i j) d := by
  rcases h with ⟨rfl, _, i, j, val⟩ | ⟨rfl, _, i, j, val⟩ | ⟨rfl, i, j, val⟩
  · refine ⟨i, j, ?_⟩
    rw [matrix, Matrix.of_apply, val]
    exact primitive.pow (by decide) (by decide)
  · refine ⟨i, j, ?_⟩
    have root : IsPrimitiveRoot (positive 8 ^ 2) 4 := primitive.pow (by decide) (by decide)
    have bound := ZMod.val_lt (e i j)
    rcases (show (e i j).val = 2 ∨ (e i j).val = 6 by omega) with r | r
    · rw [matrix, Matrix.of_apply, r]
      exact root
    · rw [matrix, Matrix.of_apply, r, show 6 = 2 * 3 by rfl, pow_mul]
      exact root.pow_of_coprime 3 (by decide)
  · refine ⟨i, j, primitive.pow_of_coprime (e i j).val ?_⟩
    exact (show ∀ z : ZMod 8, z.val % 2 = 1 → z.val.Coprime 8 by decide) (e i j) val

/-- Dephasing cancels arbitrary row and column factors from a power test. -/
theorem Dephased.power {n : ℕ} (h : Dephased e) (hn : n ∈ attainable (matrix e))
    (i j : I) : matrix e i j ^ n = 1 := by
  obtain ⟨_, r, c, _, _, powers⟩ := hn
  have col (x : I) : matrix e x 0 = 1 := by simp [matrix, h.1]
  have axis (y : I) : matrix e 0 y = 1 := by simp [matrix, h.2]
  have cross : (r i * matrix e i j * c j) * (r 0 * matrix e 0 0 * c 0) =
      matrix e i j * ((r i * matrix e i 0 * c 0) * (r 0 * matrix e 0 j * c j)) := by
    rw [col, col, axis]
    ring
  have pow := congrArg (fun z : ℂ => z ^ n) cross
  simp only [mul_pow (r i * matrix e i j * c j), mul_pow (matrix e i j),
    mul_pow (r i * matrix e i 0 * c 0), powers, mul_one] at pow
  exact pow.symm

/-- The exact level is the least attainable exponent, allowing all unit
row and column phases in the definition of attainability. -/
theorem exact_level (h : Dephased e) (hd : Level e d) :
    IsLeast (attainable (matrix e)) d := by
  constructor
  · have pos : 0 < d := by
      rcases hd with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    exact ⟨pos, fun _ => 1, fun _ => 1, fun _ => by simp, fun _ => by simp,
      fun i j => by simpa using hd.powers i j⟩
  · intro n hn
    obtain ⟨i, j, root⟩ := hd.witness
    exact Nat.le_of_dvd hn.1 (root.dvd_of_pow_eq_one n (h.power hn i j))

end BHCatalogue
