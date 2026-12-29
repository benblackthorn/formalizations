module

public import BHP3OrderedDefects

public import BHP3LiteralTangent
public import BHP3LiteralSeed

public section

/- One source-level target at the printed primitive root. No input
matrix, rank bound, numerical ticket, or Galois premise. -/
namespace BHP3Rect.Numbered
open Level Gauss Stack Paired Butson.LinearDephase

private theorem read_pair {I : Type} [Fintype I] (χ : Phase ℂ)
    (A : I → I → F) (a : I) {m n : ℕ}
    (h : Module.finrank ℝ ↥(tangent Complex.ofRealHom χ A ⊓ anchored ℝ a) = m ∧
      Module.finrank ℚ ↥(tangent (Rat.castHom ℂ) χ A ⊓ anchored ℚ a) = n) :
    defects (entries χ A) a = (m,n) := by
  rw [defects,rows_read,rows_read,h.1,h.2]

theorem isolated_square :
    let H := printed fifthRoot
    let S := tensorSquare H
    defects H (false,0) = (0,0) ∧
    defects S ((false,0),(false,0)) = (419,259) ∧
    IsLeast (attainable H) 5 ∧ IsLeast (attainable S) 5 ∧
    Fintype.card Site = 100 ∧ Fintype.card Axis = 10 ∧ BH5 H ∧ BH5 S := by
  have h := printed_primitive
  have a := seed_result fifthRoot h
  have b := square_result fifthRoot h
  dsimp only
  rw [← read_square fifthRoot h,← read_seed fifthRoot h]
  refine ⟨?_,?_,a.2,b.2.2,b.1,by decide,a.1,b.2.1⟩
  · exact read_pair (phase fifthRoot h) Transport.cell Stack.origin (seed_defects fifthRoot h)
  · exact read_pair (phase fifthRoot h) Square.ordinary (Stack.origin,Stack.origin)
      (square_defects fifthRoot h)

end BHP3Rect.Numbered
