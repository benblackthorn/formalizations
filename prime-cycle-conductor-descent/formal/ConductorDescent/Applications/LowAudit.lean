module

public import ConductorDescent.Applications.LowWeight

/-!
# Certifying a low-digit window

The contents determine the domain, signature, multiplicities and
order tests. A passing bank gives the indicated contribution to
the wide-row comparison.
-/

public section

namespace ConductorDescent.Nineteen.Low.Check

open OddCatalog Nineteen.Columns SignedKeys

/-- Check a low-digit bank from its columns. -/
@[expose]
def audit (start len quota w : ℕ) (b : Bank) : Bool :=
  let m := 2^w-1
  decide (w ≤ width) &&
  ((region b start len &&& m) == m) &&
  (total b w == quota) && ordered w b

theorem verified {start len quota : ℕ} (p : ℕ × Bank)
    (h : audit start len quota p.1 p.2 = true) : Window start len quota := by
  obtain ⟨w, b⟩ := p
  simp only [audit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hw, ht⟩, hq⟩, hs⟩ := h
  have hh (i : ℕ) (hi : i < w) := region_ok (hi.trans_le hw) (tested ht (mask_bit hi))
  have hv : ∀ i < w, Valid b i := fun i hi => (hh i hi).1
  refine ⟨rows b w, ?_, separated hw hs hv, (mass_total hw hs hv).trans hq⟩
  intro u hu
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
  exact (hh i (Finset.mem_range.mp hi)).2

end ConductorDescent.Nineteen.Low.Check
