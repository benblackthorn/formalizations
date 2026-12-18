module

public import ConductorDescent.Interval.ShapeAudit

/-!
# Why a putative obstruction fails every arithmetic test

Replace each label by its exponent relative to the first
representative. Nonzero distinct magnitudes, the incidence rules
and failure of lifting rule out all positive tests.
-/

public section

namespace ConductorDescent.Interval.Shape

universe u v

open Boundary Finset Labels Motion ConductorDescent.Interval.Basis
open scoped Classical

variable {k p q i j : ℕ} {x : Label k}

private theorem sign (ord : addOrderOf x = q) {a b : ℤ}
    (e : alike q a b) : Same (a • x) (b • x) := by
  simp only [alike, Bool.or_eq_true, beq_iff_eq] at e
  rcases e with eq | neg
  · exact Or.inl ((residue ord _ _).mpr eq)
  exact Or.inr (((residue ord _ _).mpr neg).trans (neg_smul _ _))

private theorem separate_three (ord : addOrderOf x = q)
    (t : Three x ((i : ℤ) • x) ((j : ℤ) • x)) : ¬ collapse q i j := by
  simp only [collapse, Bool.or_eq_true, beq_iff_eq]
  rintro ((((h | h) | h) | h) | h)
  · exact t.second (((residue ord _ 0).mpr (by simpa using h)).trans (zero_smul _ _))
  · exact t.third (((residue ord _ 0).mpr (by simpa using h)).trans (zero_smul _ _))
  · exact t.xy (by simpa only [one_smul] using sign ord h)
  · exact t.xz (by simpa only [one_smul] using sign ord h)
  exact t.yz (sign ord h)

private theorem coefficients (w : Layout) (x : Label k) (i j : ℕ) :
    Represents x (w.first (1 : ℤ) i j) (w.first x ((i : ℤ) • x) ((j : ℤ) • x)) ∧
    Represents x (w.second (1 : ℤ) i j) (w.second x ((i : ℤ) • x) ((j : ℤ) • x)) := by
  constructor <;> intro t <;>
    rcases show t = 0 ∨ t = 1 ∨ t = 2 by omega with rfl | rfl | rfl <;>
    rcases w with (_ | _) | (_ | (_ | _)) <;>
    simp [Layout.first, Layout.second]

theorem valid (qp : q.Prime) (h : Arranged k p q) (test : ∀ w, all w q) : False := by
  obtain ⟨w, x, y, z, t, bad⟩ := h
  obtain ⟨ord, lift, ⟨i, hi, rfl⟩, j, hj, rfl⟩ := generators w qp t bad
  obtain ⟨l, r⟩ := coefficients w x i j
  have e := List.all_eq_true.mp (List.all_eq_true.mp (test w) i (List.mem_range.mpr hi)) j
    (List.mem_range.mpr hj)
  simp only [check, Bool.or_eq_true] at e
  rcases e with ((yes | yes) | yes) | yes
  · exact outside_window qp ord lift bad yes
  · exact separate_three ord t yes
  · exact clear ord l r bad.left yes
  exact clear ord r l bad.right yes

end ConductorDescent.Interval.Shape
