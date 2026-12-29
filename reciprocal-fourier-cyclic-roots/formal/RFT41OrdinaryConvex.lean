module

public import RFT41OrdinaryPoint
public import RFT41OrdinaryGauge
import Mathlib.Analysis.Convex.Contractible

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Ordinary Euler characteristic computed using singular homology. -/
noncomputable abbrev singular (s : Set E) : ℤ := ordChi s

/-- This holds for all convex sections, not just full-dimensional ones. -/
theorem convex_chi (s : Set E) (hc : Convex ℝ s) : Tame s ∧ singular s = hit s := by
  rcases s.eq_empty_or_nonempty with h | h
  · subst s
    have hn : ¬ (∅ : Set E).Nonempty := by simp
    rw [hit, ite_eq_right hn]
    exact empty_chi (∅ : Set E)
  · let := hc.contractibleSpace h
    rw [hit, ite_eq_left h]
    exact contract_chi s

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
