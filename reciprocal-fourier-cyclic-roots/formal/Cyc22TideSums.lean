module

public import Cyc22SquareTideReceipt

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Sums

/-- Scan the two high masks first and break ties with the low masks. -/
@[expose] def key (w : Word) : ℕ :=
  (w.2.2.1 * 2048 + w.2.2.2) * 4194304 + w.1 * 2048 + w.2.1

/-- A subtotal on a half-open interval certifies disjointness at the next join. -/
@[expose] def priced (A : Book) (lo hi p : ℕ) : Prop :=
  (∀ w ∈ A, lo ≤ key w ∧ key w < hi) ∧ (∑ w ∈ A, price (printWord w)) = p

/-- Contiguous, nonoverlapping ranges have additive orbit prices. -/
theorem merge {A B : Book} {lo mid hi p q : ℕ} (a : priced A lo mid p)
    (b : priced B mid hi q) (s : lo ≤ mid) (t : mid ≤ hi) :
    priced (A ∪ B) lo hi (p + q) := by
  have h : Disjoint A B := Finset.disjoint_left.mpr fun w ha hb =>
    (not_lt_of_ge (b.1 w hb).1) (a.1 w ha).2
  constructor
  · intro w hw
    rcases Finset.mem_union.mp hw with ha | hb
    · exact ⟨(a.1 w ha).1, ((a.1 w ha).2.trans_le t)⟩
    · exact ⟨s.trans (b.1 w hb).1, (b.1 w hb).2⟩
  · rw [Finset.sum_union h, a.2, b.2]

/-- Scale a checked subtotal by the common factors of the slab. -/
theorem finish {A : Book} {l h p s k : ℕ} (a : priced A l h p)
    (b : 242 * (highBits s).card * p = k) : actualPrice s A = k :=
  (congrArg (fun t => 242 * (highBits s).card * t) a.2).trans b

end Cyc22.Rect.Grading.Regular.Tide.Coast.Sums
