module

public import ConductorDescent.Interval.TriangleFilter

/-!
# Recording the phase classes

Use a constant triple for a ternary row, and otherwise record the
three distinct phase classes. The cubes of the representatives then
control the order of every entry.
-/

public section

namespace ConductorDescent.Interval.Triangles

open Boundary

/-- A surviving row with its three representatives modulo cube roots. -/
@[expose]
def Presents (W : Fin 8 → ℂ) (f : Fin 3 → ℂ) : Prop :=
  (IsRow 3 W ∧ f = 1) ∨ (Palette f ∧ ∃ i ∈ candidates, W = value f ∘ distinct i)

variable {W : Fin 8 → ℂ} {f : Fin 3 → ℂ}

theorem Eligible.presentation {k : ℕ} (h : Eligible k W) :
    ∃ f : Fin 3 → ℂ, IsRow k f ∧ Presents W f := by
  rcases h with simple | ⟨i, hi, a, ha, b, hb, pal, eq⟩
  · exact ⟨1, fun _ => one_pow k, .inl ⟨simple, rfl⟩⟩
  · refine ⟨![1, a, b], ?_, .inr ⟨pal, i, hi, eq⟩⟩
    intro j
    fin_cases j <;> first | exact one_pow k | exact ha | exact hb

theorem Presents.base (h : Presents W f) : f 0 = 1 := by
  rcases h with ⟨_, rfl⟩ | ⟨pal, _⟩
  · rfl
  · exact pal.1

theorem Presents.nonzero (h : Presents W f) (a : Fin 3) : f a ≠ 0 := by
  rcases h with ⟨_, rfl⟩ | ⟨pal, _⟩
  · exact one_ne_zero
  · exact pal.2.1 a

theorem Presents.fifteen (h : Presents W f) (fifth : ∀ a, (f a ^ 3) ^ 5 = 1) : IsRow 15 W := by
  rcases h with ⟨plain, _⟩ | ⟨_, i, _, rfl⟩
  · exact fun x => letter_of_dvd (by decide) (plain x)
  · intro x
    change value f (distinct i x) ^ (3 * 5) = 1
    rw [pow_mul, value_cube, fifth]

theorem ternary_score (h : IsRow 3 W) {z : ℂ} (nz : z ^ 3 ≠ 1) :
    score false z W = 0 := by
  have away (t) (x y) : measure false z t (W x / W y) = 0 := by
    apply measure_away
    rw [div_pow, h, h, div_one]
    exact Ne.symm nz
  have origin (t) : measure false z t 1 = 0 :=
    measure_away false (by rw [one_pow]; exact Ne.symm nz) t
  simp [score, away, origin]

end ConductorDescent.Interval.Triangles
