module

public import ConductorDescent.Applications.DigitForms
public import ConductorDescent.Applications.DigitCompact

/-!
# Reducing the digit question to homogeneous quadratics

The triangular matrix has 32 rows. A nonzero solution of the
original digit problem gives a nonzero reduced word whose
products annihilate that matrix.
-/

public section

namespace ConductorDescent.DigitCheck

open Motion

/-- Thirty-two quadratic forms on the reduced coordinates. -/
@[expose]
def quadratics (B : Batch) (d : ℕ) (R : ℕ → Lanes) (r : ℕ) : Lanes :=
  compact B.width d (raw B d R r) d

/-- A nonzero point on the 32 homogeneous quadratics. -/
@[expose]
def Point (w p d : ℕ) (Q : ℕ → Lanes) : Prop :=
  ∃ y z, Products d z y ∧ Satisfies w p (triangle d) 32 Q z ∧ ∃ i < d, y i ≠ 0

/-- Every solution is encoded by the rows R. -/
@[expose]
def Spans (B : Batch) (p d : ℕ) (R : ℕ → Lanes) : Prop :=
  ∀ u v, Solution (B.row p) (B.code p) u v → ∃ y, Encodes B p d R u v y

variable {B : Batch} {p d : ℕ} {R : ℕ → Lanes} {u v : ResidueWord} {y : Word}

theorem Encodes.point_of_nonzero (h : Encodes B p d R u v y) (hp : p < B.width)
    (hs : Solution (B.row p) (B.code p) u v) (hx : ¬(u = 0 ∧ v = 0)) :
    Point B.width p d (quadratics B d R) := by
  obtain ⟨z, hz⟩ := has_products d y
  refine ⟨y, z, hz, fun r hr => ?_, ?_⟩
  · rw [quadratics, compact_form hz hp]
    exact h.forms hp hs r hr
  by_contra! hy
  apply hx
  apply join_zero
  intro i hi
  rw [h i hi, score]
  exact Finset.sum_eq_zero fun j hj => by rw [hy j (Finset.mem_range.mp hj), mul_zero]

theorem coordinates_span (hp : p < B.width) (hn : B.row p < 327)
    (hd : (dimension B d).testBit p = true) : Spans B p d (coordinates B d) :=
  fun _ _ h => h.coordinates hp hn hd

theorem Spans.collapse (h : Spans B p d R) (hp : p < B.width)
    (hq : ¬Point B.width p d (quadratics B d R)) : Collapse (B.row p) (B.code p) := by
  intro u v hs
  obtain ⟨y, hy⟩ := h u v hs
  exact by_contra fun hx => hq (hy.point_of_nonzero hp hs hx)

end ConductorDescent.DigitCheck
