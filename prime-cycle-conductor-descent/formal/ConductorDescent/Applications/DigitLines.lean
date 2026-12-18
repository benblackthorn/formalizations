module

public import ConductorDescent.Applications.DigitTrials

/-!
# Excluding normalized tails

The affine tests first remove positions ruled out by the
constant column, then test the recovered candidates. Their
success on a set of tails excludes points with those tails.
-/

public section

namespace ConductorDescent.DigitCheck

/-- Check q proposed tails by the affine rows and the original forms. -/
@[expose]
def examine (w q k e m t : ℕ) (Q A : ℕ → Lanes) : Bool :=
  let P := pivot w (triangle (k + e)) 32 Q
  let M := affineMatrix w q k e A P
  let L := pivot (w * q) (k + 1) m M
  sweep w q k e A Q L t (active (w * q) k L)

/-- Examine all projective tails together. -/
@[expose]
def allLines (w k e m t : ℕ) (Q : ℕ → Lanes) : Bool :=
  examine w (space e) k e m t Q (rays w e)

/-- Nonzero points with a normalized tail are excluded. -/
@[expose]
def NoTail (w p k e : ℕ) (Q : ℕ → Lanes) : Prop :=
  ∀ y z, Products (k + e) z y → Satisfies w p (triangle (k + e)) 32 Q z →
    NormalTail k (k + e) y → False

variable {w p q k e o m t : ℕ} {Q A : ℕ → Lanes} {y z : Word}

theorem TailAt.exam_fails (h : TailAt w p o k e A y) (hp : p < w) (ho : o < q)
    (hz : Products (k + e) z y) (hs : Satisfies w p (triangle (k + e)) 32 Q z)
    (hm : triangle k + m ≤ triangle (k + e)) :
    ¬examine w q k e m t Q A = true := by
  have he := h.satisfies hp ho hz hs hm
  have hb := field_bound hp ho
  exact h.sweep_fails hp ho hz hs he (kept
    (mt hit_bit.mp (not_not.mpr (he.last_constant hb))) (mask_bit hb))

theorem no_tail (hp : p < w) (hm : triangle k + m ≤ triangle (k + e))
    (h : allLines w k e m t Q = true) : NoTail w p k e Q := by
  intro y z hz hs hy
  obtain ⟨o, ho, ha⟩ := hy.covers hp
  exact TailAt.exam_fails ha hp ho hz hs hm h

theorem NoTail.no_point (h : NoTail w p k e Q) (hp : p < w)
    (hl : (locked w (k + e) k Q).testBit p = true) : ¬Point w p (k + e) Q := by
  intro hx
  obtain ⟨y, z, hz, hs, hy⟩ := hx.normalize hp hl
  exact h y z hz hs hy

end ConductorDescent.DigitCheck
