module

public import ConductorDescent.Applications.DigitWindows

/-!
# Comparing proposed coefficient arrays

Test all three planes after choosing a canonical encoding of
zero. The comparison transfers every homogeneous solution to
the proposed array.
-/

public section

namespace ConductorDescent.DigitCheck

/-- Set both auxiliary planes to zero wherever the scalar is zero. -/
@[expose]
def canonical (x : Lanes) : Lanes := ⟨x.nz, x.nz &&& x.two, x.nz &&& x.neg⟩

/-- Check all coefficient planes against the canonical representation. -/
@[expose]
def sameRows (Q E : ℕ → Lanes) : ℕ → Bool
  | 0 => true
  | r + 1 =>
    let a := canonical (Q r)
    let b := E r
    a.nz == b.nz && a.two == b.two && a.neg == b.neg && sameRows Q E r

variable {w p d n r : ℕ} {Q E : ℕ → Lanes} {z : Word}

theorem at_canonical (x : Lanes) (i : ℕ) : (canonical x).atBit i = x.atBit i := by
  simp only [canonical, Lanes.atBit, Nat.testBit_and]
  cases x.nz.testBit i <;> rfl

private theorem eq_planes {x z : Lanes} (hn : x.nz = z.nz) (ht : x.two = z.two)
    (hs : x.neg = z.neg) : x = z := by
  cases x
  cases z
  congr

theorem checked_rows (h : sameRows Q E n = true) (hr : r < n) :
    canonical (Q r) = E r := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sameRows, Bool.and_eq_true, beq_iff_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hl | rfl
    · exact ih h.2 hl
    exact eq_planes h.1.1.1 h.1.1.2 h.1.2

theorem Satisfies.transfer (h : Satisfies w p d n Q z) (he : sameRows Q E n = true) :
    Satisfies w p d n E z := by
  intro r hr
  rw [← checked_rows he hr]
  simpa only [score, coeff, at_canonical] using h r hr

theorem Point.transfer (h : Point w p d Q) (he : sameRows Q E 32 = true) :
    Point w p d E := by
  obtain ⟨y, x, hx, hs, hy⟩ := h
  exact ⟨y, x, hx, hs.transfer he, hy⟩

end ConductorDescent.DigitCheck
