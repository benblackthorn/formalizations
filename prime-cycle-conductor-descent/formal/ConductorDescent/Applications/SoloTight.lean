module

public import ConductorDescent.Applications.SoloConclusion

/-!
# The same tests on integer heights

The two-bit statements concern only the residues of a frame.
The split conclusions therefore hold directly on its heights.
-/

public section

namespace ConductorDescent.Solo

open Motion Refinement DigitCheck

variable {U V : Heights} {n : ℕ}

theorem both_integer (hn : n < 327) (hx : oddSites U = leftMask n)
    (hy : oddSites V = rightMask n) (hc : Counts 0 U V)
    (hf : Full U ∨ Full V) : ¬Unsplit 4 U ∧ ¬Unsplit 4 V := by
  have keep (X : Heights) : Compatible id X := fun _ _ => rfl
  have bits (X : Heights) : oddSites (recode id X) = oddSites X :=
    recode_odd (g := id) (fun _ => rfl) X
  have same (X : Heights) : Full (recode id X) ↔ Full X := by simp [Full, recode]
  have lift (X : Heights) (h : Unsplit 4 X) : Unsplit 4 (recode id X) := by
    intro i j hij
    simp only [recode, id_eq, Int.emod_emod] at hij ⊢
    apply h
    omega
  have he := both_split hn (recode_bits id U) (recode_bits id V)
    ((bits U).trans hx) ((bits V).trans hy) (hc.carry rfl (keep U) (keep V))
    (hf.imp (same U).mpr (same V).mpr)
  exact ⟨mt (lift U) he.1, mt (lift V) he.2⟩

end ConductorDescent.Solo
