module

public import ConductorDescent.Applications.MiddlePhysical
public import ConductorDescent.Applications.MiddleSteady

/-!
# At span three both rows fill the interval

A full row selects one of the two parity classes on the
roster. Use the corresponding order of the linear equation
to rule out a missing middle height on the opposite row.
-/

public section

namespace ConductorDescent.MiddleMasks

open Motion Crossings HeightFactors

open DigitCheck

variable {U V : Heights} {a b : ℤ} {n : ℕ} {r : Bool}

private theorem first (h : Band U a 3) (hm : oddSites U = Solo.sites n r)
    (he : Solo.useOdd n r = Refinement.low (a + 1)) :
    Pair (Solo.column n r (Solo.useOdd n r)) U (a + 1) (a + 3) := by
  rw [← Solo.position_eq hm, he]
  intro i _
  have := h.limits (time i)
  rw [Solo.positions, Solo.chosen, beq_iff_eq, Bool.eq_iff_iff]
  simp only [Refinement.low, decide_eq_true_eq]
  omega

private theorem other (h : Band U a 3) (hm : oddSites U = Solo.sites n r)
    (he : Solo.useOdd n r ≠ Refinement.low (a + 1)) :
    Pair (Solo.column n r (Solo.useOdd n r)) U (a + 2) a := by
  rw [← Solo.position_eq hm]
  intro i _
  have := h.limits (time i)
  cases hb : Solo.useOdd n r <;>
    simp [Solo.positions, Solo.chosen, Refinement.low, hb] at he ⊢ <;> omega

theorem fill (hn : n < 327) (h : Band U a 3) (g : Band V b 3)
    (hc : Counts 0 U V) (hm : oddSites U = Solo.sites n r) (hu : Occupied U a) :
    Occupied V b := by
  by_contra hv
  obtain ⟨ha, hb⟩ := necessary h g hc hu hv
  by_cases he : Solo.useOdd n r = Refinement.low (a + 1)
  · have hh : ∃ i, U i = a + 3 := h.high
    exact exclude hn (first h hm he) hc.first hu.1 hh (by omega) (by omega) (by omega) ha
  exact exclude hn (other h hm he) hc.first hu.2 h.low (by omega) (by omega) (by omega) hb

end ConductorDescent.MiddleMasks
