module

public import BHMainPlantBox
public import BHT1LiteralTower

import BHMainExceptionalGrid

public section

noncomputable section

namespace BHMain.Box
open BHT11Amplify BHT11Levels
open Butson.TensorScale.Literal (pair)
open Butson.SheetMeasure.Physical
open scoped ComplexConjugate BigOperators

variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {z : ℂ} {H : Matrix I I ℂ}

omit [Fintype I] [DecidableEq I] in
theorem pair_exhibits (box : exhibits H z) : exhibits (pair H) z := by
  obtain ⟨a,b,c,d,e⟩ := box
  refine ⟨(a,b),(b,b),(c,d),(d,d),?_⟩
  change (H a c * conj (H b d)) * (H b d * conj (H b d)) =
    (H a d * conj (H b d)) * (H b c * conj (H b d)) * z
  calc
    _ = H a c * H b d * (conj (H b d))^2 := by ring
    _ = _ := by rw [e]; ring

omit [DecidableEq I] in
theorem bar_hadamard (h : hadamard H) : hadamard (Exceptional.bar H) := by
  have eq (i t j : I) :
      Exceptional.bar H i j * conj (Exceptional.bar H t j) = H t j * conj (H i j) := by
    simp [Exceptional.bar, mul_comm]
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    rw [eq, h.1]
  · intro i
    simp_rw [eq]
    exact h.2.1 i
  · intro i t ne
    simp_rw [eq]
    exact h.2.2 t i ne.symm

omit [DecidableEq I] in
theorem pair_hadamard (h : hadamard H) : hadamard (pair H) :=
  Exceptional.grid_hadamard (A:=H) (D:=Exceptional.bar H) h (bar_hadamard h)

theorem pair_balanced [Nonempty I] (h : hadamard H) :
    Balanced (pair H) := balanced (pair_hadamard h)

end BHMain.Box
