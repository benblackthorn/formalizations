module

public import ADScale

/-! The two stages of the descent for a fixed killing integer. -/

public section
noncomputable section

namespace ApproximateDuality

/-- The weighted conclusion of the descent for h ≥ 1, including the point-bound case. -/
@[expose] def largeCase (q : ℕ) (C : ℝ) : Prop :=
  ∀ (G D : Type) [Fintype G] [Fintype D] [AddCommGroup G] [AddCommGroup D],
    (∀ x : G, q • x = 0) → ∀ e : G → D → ℂ, perfect e →
    ∀ (p : Law G) (r : Law D) (f : G → ℂ) (g : D → ℂ) (h : ℝ),
    (∀ x, ‖f x‖ ≤ 1) → (∀ y, ‖g y‖ ≤ 1) → 1 ≤ h →
    (2 : ℝ) ^ (-h) ≤ ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * f x * g y * e x y‖ →
    rectangle p r e ((q : ℝ) ^ C * Real.sqrt (bits (Fintype.card G) * h))

/-- The intermediate product of cosets after projecting independent powers. -/
@[expose] def orthogonalPieces {G D : Type} [Fintype G] [Fintype D]
    [AddCommGroup G] [AddCommGroup D] (p : Law G) (r : Law D) (e : G → D → ℂ) (L : ℝ) : Prop :=
  ∃ (H : AddSubgroup G) (K : AddSubgroup D) (x : G) (y : D),
    (2 : ℝ) ^ (-(2 * L)) ≤ cosetMass p H x * cosetMass r K y ∧
    ∀ u ∈ H, ∀ v ∈ K, e u v = 1

end ApproximateDuality
