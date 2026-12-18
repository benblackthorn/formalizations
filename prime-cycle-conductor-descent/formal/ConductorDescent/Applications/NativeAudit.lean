module

public import ConductorDescent.Applications.NativeZone

/-!
# Soundness of one bank of proposed representatives

A successful bank contributes its checked weight to the indicated
window. The proof uses the row contents, the strict order test and
the opposite-key comparison. It is independent of the algorithm
that produced the columns.
-/

public section

namespace ConductorDescent.Nineteen.Columns

open OddCatalog SignedKeys

/-- A complete window test, including width and parameter bounds. -/
@[expose]
def audit (x y start len quota w : ℕ) (b : Bank) : Bool :=
  let m := 2^w-1
  decide (x < 19 ∧ y < 19 ∧ start+len ≤ 181 ∧ w ≤ width) &&
  ((region b x y start len &&& m) == m) &&
  ((w + pop (chosen b &&& m)) == quota) && sorted w b

theorem verified {x y start len quota : ℕ} (p : ℕ × Bank)
    (h : audit x y start len quota p.1 p.2 = true) : Window x y start len quota := by
  obtain ⟨w, b⟩ := p
  simp only [audit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hx, hy, hl, hw⟩, ht⟩, hq⟩, hs⟩ := h
  have hh (i : ℕ) (hi : i < w) :=
    region_ok (hi.trans_le hw) hx hy hl (tested ht (mask_bit hi))
  have hv : ∀ i < w, Valid b i := fun i hi => (hh i hi).1
  refine ⟨rows b w, ?_, separated hw hs hv, (weight_sum hw hs hv).trans hq⟩
  intro u hu
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
  exact (hh i (Finset.mem_range.mp hi)).2

end ConductorDescent.Nineteen.Columns
