module

public import BHSeedEncoding

public section
noncomputable section

namespace BHRamification.Eighth

open BHPrintedPair.P8 (positive)
open scoped ComplexConjugate

private def horizontal : Data :=
  ⟨(-1,0,1,-1), (0,-1,0,0), (0,0,0,4), (-4,-8,0,8), (0,-4,0,0),
   (-8,0,0,0), (-12,4,-12,0), (0,8,-12,8), (4,0,-4,4)⟩

private def verticalTable : Data :=
  ⟨(-1,0,-1,-1), (0,1,0,0), (-4,0,-4,-4), (-12,0,0,0), (-4,4,4,0),
   (-8,0,0,0), (-8,12,8,0), (0,8,4,-8), (0,0,0,-4)⟩

private theorem hor : Encodes z0 w0 horizontal := by
  rw [← move_zero]
  exact ⟨sH.1, by simp [horizontal, val, w0], a1H.1, a2H.1, a3H.1,
    b0H.1, b1H.1, b2H.1, b3H.1⟩

private theorem vert : Encodes (tr z0) (-w0) verticalTable := by
  exact ⟨sV.1, by simp [verticalTable, val, w0], a1V.1, a2V.1, a3V.1,
    b0V.1, b1V.1, b2V.1, b3V.1⟩

theorem horizontalRoots (j : Fin 3) :
    cubic z0 w0 (x0 j) = 0 ∧ den z0 (x0 j) ≠ 0 ∧
    ‖den z0 (x0 j)‖ ^ 2 =
      ![48 + 32 * Real.sqrt 2,48 + 32 * Real.sqrt 2,272 + 192 * Real.sqrt 2] j ∧
    mate z0 (x0 j) = ![-Complex.I,-Complex.I,Complex.I] j := by
  fin_cases j
  · have a : x0 0 = val (0,0,1,0) := by simp [x0, val, square]
    have b : -Complex.I = val (0,0,-1,0) := by simp [val, square]
    have t := sideAt (u := 48) (v := 32) hor a b (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by norm_num)
    simpa [sub_eq_add_neg] using t
  · have a : x0 1 = val (-1,0,0,0) := by simp [x0, val]
    have b : -Complex.I = val (0,0,-1,0) := by simp [val, square]
    have t := sideAt (u := 48) (v := 32) hor a b (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by norm_num)
    simpa [sub_eq_add_neg] using t
  · have a : x0 2 = val (0,0,0,-1) := by simp [x0, val, seventh]
    have b : Complex.I = val (0,0,1,0) := by simp [val, square]
    have t := sideAt (u := 272) (v := 192) hor a b (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by norm_num)
    simpa [sub_eq_add_neg] using t

theorem verticalRoots (j : Fin 3) :
    cubic (tr z0) (-w0) (p0 j) = 0 ∧ den (tr z0) (p0 j) ≠ 0 ∧
    ‖den (tr z0) (p0 j)‖ ^ 2 =
      ![48 + 32 * Real.sqrt 2,48 - 32 * Real.sqrt 2,16] j ∧
    mate (tr z0) (p0 j) = ![Complex.I,Complex.I,-Complex.I] j := by
  fin_cases j
  · have a : p0 0 = val (-1,0,0,0) := by simp [p0, val]
    have b : Complex.I = val (0,0,1,0) := by simp [val, square]
    have t := sideAt (u := 48) (v := 32) vert a b (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by norm_num)
    simpa [sub_eq_add_neg] using t
  · have a : p0 1 = val (0,0,-1,0) := by simp [p0, val, square]
    have b : Complex.I = val (0,0,1,0) := by simp [val, square]
    have t := sideAt (u := 48) (v := -32) vert a b (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by norm_num)
    simpa [sub_eq_add_neg] using t
  · have a : p0 2 = val (0,0,0,-1) := by simp [p0, val, seventh]
    have b : -Complex.I = val (0,0,-1,0) := by simp [val, square]
    have t := sideAt (u := 16) (v := 0) vert a b (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by norm_num)
    simpa [sub_eq_add_neg] using t


end BHRamification.Eighth
end
