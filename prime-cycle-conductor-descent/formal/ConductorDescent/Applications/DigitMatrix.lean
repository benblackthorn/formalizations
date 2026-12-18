module

public import ConductorDescent.Applications.DigitBasis
public import ConductorDescent.Applications.DigitProjection
public import ConductorDescent.Applications.DigitEdges
public import ConductorDescent.Applications.DigitSites

/-!
# Parametrizing solutions of the digit systems

Take the pivot, the four cell sums, fourteen directed first
moments, and fourteen coordinates of each projected word.
The resulting 47 by 58 matrix contains only necessary linear
equations. No assertion of independence is needed.
-/

public section

namespace ConductorDescent.DigitCheck

open Motion

/-- A linear subsystem of the digit constraints. -/
@[expose]
def matrix (B : Batch) (r : ℕ) : Lanes :=
  if r < 5 then siteRow B r
  else if r < 19 then edgeRow B (r - 4)
  else if r < 33 then projectionRow B false (r - 19)
  else projectionRow B true (r - 33)

/-- Pivots of the linear subsystem. -/
@[expose]
def pivots (B : Batch) : ℕ → Lanes := pivot B.width 58 47 (matrix B)

/-- Bits where precisely d free columns remain in the subsystem. -/
@[expose]
def dimension (B : Batch) (d : ℕ) : ℕ := tally B.width (pivots B) 58 d

/-- Coefficients reconstructing the physical digits. -/
@[expose]
def coordinates (B : Batch) (d : ℕ) : ℕ → Lanes :=
  basis B.width 58 47 d (matrix B)

variable {B : Batch} {p d : ℕ} {u v : ResidueWord}

theorem Solution.linear_system (h : Solution (B.row p) (B.code p) u v) (hp : p < B.width)
    (hn : B.row p < 327) : Satisfies B.width p 58 47 (matrix B) (join u v) := by
  intro r hr
  rw [matrix]
  split
  · exact h.site hp hn ‹_›
  split
  · exact h.edge hp (by omega) (by omega)
  split <;> exact h.project hp _ _

theorem Solution.coordinates (h : Solution (B.row p) (B.code p) u v) (hp : p < B.width)
    (hn : B.row p < 327) (hd : (dimension B d).testBit p = true) :
    ∃ y, ∀ i < 58, join u v i = score B.width p d (DigitCheck.coordinates B d i) y :=
  (h.linear_system hp hn).parametrize_checked hp hd

end ConductorDescent.DigitCheck
