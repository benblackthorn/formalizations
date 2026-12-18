module

public import ConductorDescent.Applications.RefinementCheck

/-!
# A missing residue makes the high bit constant on one parity class
-/

public section

namespace ConductorDescent.Refinement

open Motion

open DigitCheck

/-- Each of the four residue classes occurs. -/
@[expose]
def Full (U : Heights) : Prop := ∀ k : Fin 4, ∃ i, U i % 4 = k.val

variable {U V : Heights} {n : ℕ}

/-- If there is a missing code, that parity has at most one high bit. -/
theorem simple_of_not_full (h : ¬Full U) : ∃ b e, Simple U b e := by
  obtain ⟨k, hk⟩ := not_forall.mp h
  refine ⟨!low k.val, !high k.val, fun i => ?_⟩
  have hn : U i % 4 ≠ (k.val : ℤ) := fun hi => hk ⟨i, hi⟩
  have h₀ := k.isLt
  by_cases a : U i % 2 = 1 <;> by_cases b : (k.val : ℤ) % 2 = 1 <;>
    by_cases c : 2 ≤ U i % 4 <;> by_cases d : 2 ≤ (k.val : ℤ) % 4 <;>
    first | omega | simp [low, high, a, b, c, d]

theorem full_refinement (h : Interval 0 5232) (hn : n < 327) (hu : FourCodes U)
    (hv : FourCodes V) (hx : oddSites U = leftMask n) (hy : oddSites V = rightMask n)
    (hc : Counts 4 U V) (hf : ¬(Full U ∨ Full V)) : Unsplit 4 U ∧ Unsplit 4 V := by
  obtain ⟨b, e, hs⟩ := simple_of_not_full (fun he => hf (Or.inl he))
  obtain ⟨c, f, ht⟩ := simple_of_not_full (fun he => hf (Or.inr he))
  apply simple_of_settled _ hu hv hx hy hs ht hc
  intro d hd
  have hh := h (n * 16 + d) (Nat.zero_le _) (by omega)
  rwa [show (n * 16 + d) / 16 = n by omega, show (n * 16 + d) % 16 = d by omega] at hh

end ConductorDescent.Refinement
