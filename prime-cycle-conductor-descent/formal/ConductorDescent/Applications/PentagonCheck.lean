module

public import ConductorDescent.Applications.PentagonPayload
public import ConductorDescent.Applications.PentagonAudit

/-!
# Verification of one comparison bank

The code columns and the parent list determine every tested
quantity. A further column marks groups claimed to consist of
plain rows. The reported records are read at the indicated
positions before they can serve as the retained marker.
-/

public section

namespace ConductorDescent.Pentagon.Check

open Binary Grid OddCatalog Nineteen.SignedKeys


/-- Code and plain-marker columns, parent indices, and report positions. -/
abbrev Offer := List (List ℕ) × List ℕ × List ℕ

/-- Reconstruct the sheet and test every required comparison. -/
@[expose]
def audit (s : Stage) (lo hi n : ℕ) (xs : List ℕ) (o : Offer) :=
  let b : Sheet := ⟨o.1, o.2.1⟩
  let m := 2^n-1
  let a := Scan.trace (b.payload s) (outputSize s) xs o.2.2
  decide (n ≤ width) && decide (lo < 2^s.keyBits) &&
    (((b.allowed s &&& b.band s lo hi) &&& m) == m) &&
    Scan.ordered b.raw (b.key s false) (b.key s true) s.length s.keyBits n
      a (b.raw s.length) (b.active s 0)

theorem checked {s : Stage} {lo hi n : ℕ} {xs : List ℕ}
    (hs : s.Basis) (hq : s.q ≤ 100) (o : Offer) (h : audit s lo hi n xs o = true) :
    Scan.Window s.test lo hi n xs := by
  simp only [audit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hn, hl⟩, hu⟩, ht⟩ := h
  apply Scan.window_of_bank (Scan.sorted hn ht)
  intro i hj
  have hw := hj.trans_le hn
  have hv := tested hu (mask_bit hj)
  rw [Nat.testBit_and, Bool.and_eq_true] at hv
  obtain ⟨hf, ha⟩ := Sheet.permitted hw hq hv.1
  obtain ⟨ha₁, ha₂⟩ := hf.inside hs hq hl hv.2
  exact ⟨ha, ha₁, ha₂, hf.read_key hs hq false, hf.read_key hs hq true,
    hf.active_bit, hf.output hs hq⟩

end ConductorDescent.Pentagon.Check
