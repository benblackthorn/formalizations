module

public import ConductorDescent.Statements.CyclicPairs
import ConductorDescent.Interval.ClassMoves

/-!
# Independent placements at order eight

A placement is a choice of adjoint followed by a translation. Placements
compose, and a common power or time automorphism can be moved past them.
-/

public section

namespace ConductorDescent.Interval.Mixed

open ClassMoves

/-- One choice of orientation and origin. -/
abbrev Placement := Bool × Fin 8

/-- A complex row on the cyclic time group of order eight. -/
abbrev Row := CyclicTime 8 → ℂ

/-- Conjugate and reverse time. -/
@[expose]
def adjoint (W : Row) : Row := fun x => star (W x⁻¹)

/-- Translate the chosen orientation of a row. -/
@[expose]
def place (i : Placement) (W : Row) : Row :=
  fun x => (if i.1 then adjoint W else W) (x * Multiplicative.ofAdd (α := ZMod 8) i.2)

variable {A B : Row}

theorem place_injective (i : Placement) : Function.Injective (place i) := by
  intro A B e
  let t : CyclicTime 8 := Multiplicative.ofAdd i.2
  funext x
  cases h : i.1
  · simpa [place, h, t] using congrFun e (x * t⁻¹)
  · simpa [place, h, t, adjoint] using congrArg star (congrFun e (x⁻¹ * t⁻¹))

/-- Another translation changes the origin alone. -/
theorem translate_place (i : Placement) (W : Row) (u : CyclicTime 8) :
    (fun x => place i W (x * u)) = place (i.1, Fin.add u.toAdd i.2) W := by
  funext x
  exact congrArg (if i.1 then adjoint W else W) (mul_assoc x u (Multiplicative.ofAdd i.2))

/-- Taking the adjoint reverses the shift and toggles orientation. -/
theorem adjoint_place (i : Placement) (W : Row) :
    adjoint (place i W) = place (!i.1, -i.2) W := by
  rcases i with ⟨a, t⟩
  let u : CyclicTime 8 := Multiplicative.ofAdd t
  have flip : Multiplicative.ofAdd (α := ZMod 8) (-t) = u⁻¹ := rfl
  cases a <;> funext x <;> simp [place, adjoint, flip, u, mul_comm]

/-- A sequence of placements is a single placement. -/
theorem place_place (i j : Placement) (W : Row) : ∃ l, place i (place j W) = place l W := by
  rcases i with ⟨a, t⟩
  cases a
  · exact ⟨_, translate_place j W (Multiplicative.ofAdd t)⟩
  · change ∃ l,
      (fun x => adjoint (place j W) (x * Multiplicative.ofAdd (α := ZMod 8) t)) = place l W
    rw [adjoint_place]
    exact ⟨_, translate_place _ W (Multiplicative.ofAdd t)⟩

/-- A common power commutes with both parts of a placement. -/
theorem place_power (i : Placement) (W : Row) (m : ℕ) :
    (fun x => place i W x ^ m) = place i (fun x => W x ^ m) := by
  rcases i with ⟨a, t⟩
  cases a
  · rfl
  · exact funext fun x => (star_pow _ m).symm

/-- A time automorphism moves the origin by the inverse automorphism. -/
theorem place_time (i : Placement) (W : Row) (σ : CyclicTime 8 ≃* CyclicTime 8) :
    place i W ∘ σ =
      place (i.1, (σ.symm (Multiplicative.ofAdd i.2)).toAdd) (W ∘ σ) := by
  rcases i with ⟨a, t⟩
  cases a <;> funext x <;> simp [place, adjoint]

/-- Both placements can be made by the generating moves on normalized pairs. -/
theorem place_both {k : ℕ} (hk : 0 < k) {P : ↥(normalizedPairs k (CyclicTime 8))}
    (h : (A, B) ∈ cyclicClass k P) (i j : Placement) :
    (place i A, place j B) ∈ cyclicClass k P := by
  let U := if i.1 then adjoint A else A
  let V := if j.1 then adjoint B else B
  have left : (U, B) ∈ cyclicClass k P := by
    unfold U
    split
    · exact advance hk (by decide) h (.inr (.inr (.inr (.inr (.inl rfl)))))
    · exact h
  have both : (U, V) ∈ cyclicClass k P := by
    unfold V
    split
    · exact advance hk (by decide) left (.inr (.inr (.inr (.inr (.inr rfl)))))
    · exact left
  exact advance hk (by decide) both
    (.inl ⟨Multiplicative.ofAdd i.2, Multiplicative.ofAdd j.2, rfl⟩)

end ConductorDescent.Interval.Mixed
