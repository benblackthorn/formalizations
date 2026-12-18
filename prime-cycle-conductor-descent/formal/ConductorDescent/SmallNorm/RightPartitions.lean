module

public import ConductorDescent.SmallNorm.TenNumbers
import ConductorDescent.SmallNorm.DoubleFirst
import ConductorDescent.SmallNorm.DoubleMiddle
import ConductorDescent.SmallNorm.DoubleLast
import ConductorDescent.SmallNorm.TrianglesFirst
import ConductorDescent.SmallNorm.TrianglesMiddle
import ConductorDescent.SmallNorm.TrianglesLast

/-!
# Checking the companion at order ten

The cases with two free triangles have already been checked in
three parts, according to the first offset. The remaining cases
have at most one free cycle.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten

private theorem combine (f : Bool) (V : Fin 36 → Fin 36 → Word)
    (first : ∀ (x : Fin 12) (y : Fin 36), x.val ≤ y.val →
      Screened f (V ⟨x.val, by omega⟩ y))
    (middle : ∀ (x : Fin 12) (y : Fin 36), 12 + x.val ≤ y.val →
      Screened f (V ⟨12 + x.val, by omega⟩ y))
    (last : ∀ (x : Fin 12) (y : Fin 36), 24 + x.val ≤ y.val →
      Screened f (V ⟨24 + x.val, by omega⟩ y))
    {x y : Fin 36} (h : x ≤ y) : Screened f (V x y) := by
  by_cases a : x.val < 12
  · exact first ⟨x, a⟩ y h
  by_cases b : x.val < 24
  · have eq : x = ⟨12 + (x.val - 12), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [eq]
    exact middle ⟨x.val - 12, by omega⟩ y (by dsimp; omega)
  have eq : x = ⟨24 + (x.val - 24), by omega⟩ := Fin.ext (by dsimp; omega)
  rw [eq]
  exact last ⟨x.val - 24, by omega⟩ y (by dsimp; omega)

private theorem five_test : ∀ x r,
    Admitted true (five x) r → RightTest (five x) r := by
  intro x
  fin_cases x <;> unfold Admitted RightTest <;> decide +kernel

private theorem three_test : ∀ x r,
    Admitted true (three x) r → RightTest (three x) r := by
  intro x
  fin_cases x <;> unfold Admitted RightTest <;> decide +kernel

private theorem seven_test : ∀ x r,
    Admitted false (seven x) r → RightTest (seven x) r := by
  intro x
  fin_cases x <;> unfold Admitted RightTest <;> decide +kernel

private theorem fixedSeventh_test : ∀ x r,
    Admitted false (fixedSeventh x) r → RightTest (fixedSeventh x) r := by
  intro x
  fin_cases x <;> unfold Admitted RightTest <;> decide +kernel

private theorem fixedFifteenth_test : ∀ x r,
    Admitted true (fixedFifteenth x) r → RightTest (fixedFifteenth x) r := by
  intro x
  fin_cases x <;> unfold Admitted RightTest <;> decide +kernel

theorem right_test {f : Bool} {W : Word} {r : Fin 126} (h : Second f W)
    (ok : Admitted f W r) : RightTest W r := by
  cases f
  · change Seventh W at h
    rcases h with ⟨x, y, le, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact (combine false double double_first double_middle double_last le).apply ok
    · exact seven_test _ _ ok
    · exact fixedSeventh_test _ _ ok
  change Fifteenth W at h
  rcases h with ⟨x, y, le, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact (combine true triangles triangles_first triangles_middle triangles_last le).apply ok
  · exact three_test _ _ ok
  · exact five_test _ _ ok
  · exact fixedFifteenth_test _ _ ok

end ConductorDescent.SmallNorm.Time.Ten
