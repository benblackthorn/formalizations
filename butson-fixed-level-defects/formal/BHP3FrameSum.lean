module

public import BHP3FramePieces
public import BHP3MarginActual

public section

/- One linear synthesis in the literal physical space. -/
namespace BHP3Rect.Paired
open Gauss Spectrum Spectrum.Listed Transport

private theorem cell_add (x y : Vec) (w : Wave) :
    cellAt (x+y) w = cellAt x w + cellAt y w := by
  funext i
  rcases i with (a|j)
  · rcases w with ⟨k,p|q⟩ <;> simp [cellAt,lineAt]
  · rfl

private theorem cell_mul (c : ℂ) (x : Vec) (w : Wave) :
    cellAt (c • x) w = c • cellAt x w := by
  funext i
  rcases i with (a|j)
  · rcases w with ⟨k,p|q⟩ <;> simp [cellAt,lineAt]
  · rfl

theorem piece_add (χ : Phase ℂ) (t : Tag) (x y : Vec) :
    piece χ t (x+y) = piece χ t x + piece χ t y := by
  funext a
  rcases t with (z|w)
  · simp only [piece, zero_entry, Pi.add_apply, checker]
    split <;> ring1
  · simp only [piece, pull, localSeed, expand, cell_add, Matrix.mulVec_add, Pi.add_apply,
      mul_add]

theorem piece_mul (χ : Phase ℂ) (t : Tag) (c : ℂ) (x : Vec) :
    piece χ t (c • x) = c • piece χ t x := by
  funext a
  rcases t with (z|w)
  · simp only [piece, zero_entry, Pi.smul_apply, smul_eq_mul, checker]
    split <;> ring1
  · simp only [piece, pull, localSeed, expand, cell_mul, Matrix.mulVec_smul, Pi.smul_apply,
      smul_eq_mul]
    ring1

/-- Synthesize the full array by summing the contributions of all frequencies. -/
@[expose] noncomputable def combine (χ : Phase ℂ) : Vec →ₗ[ℂ] Tape ℂ where
  toFun x := ∑ t : Tag, piece χ t x
  map_add' x y := by simp only [piece_add, Finset.sum_add_distrib]
  map_smul' c x := by
    change (∑ t : Tag, piece χ t (c • x)) = c • ∑ t : Tag, piece χ t x
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun t _ => piece_mul χ t c x)

/-- Synthesis with codomain restricted to the zero-margin subspace. -/
@[expose] noncomputable def intoW {χ : Phase ℂ} (hn : χ.val 1 ≠ 1) :
    Vec →ₗ[ℂ] centered where
  toFun x := ⟨combine χ x,by
    change (∑ t : Tag, piece χ t x) ∈ centered
    apply Submodule.sum_mem
    intro t _
    exact (mem_centered _).mpr (piece_fiber hn t x).2⟩
  map_add' x y := Subtype.ext (map_add (combine χ) x y)
  map_smul' c x := Subtype.ext (map_smul (combine χ) c x)

end BHP3Rect.Paired
