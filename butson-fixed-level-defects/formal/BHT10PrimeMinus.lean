module

public import BHT10PrimeRows

public section

/- The printed tangent's literal minus summand. The two columns are ±d/2,
   so the inverse recovers the left-minus-right difference, not its double. -/
noncomputable section

namespace BHT10.Fourier

/-- Turn the two differences into opposite half-values on the paired column blocks. -/
@[expose] def spread {p : ℕ} (v : Sheet p × Sheet p) : Grid p := Matrix.of fun i c =>
  let d := if i.1 then v.2 i.2 c.2 else v.1 i.2 c.2
  if c.1 then -(d / 2) else d / 2

theorem spread_anti {p : ℕ} (v : Sheet p × Sheet p) : anti (spread v) := by
  intro i j
  rfl

theorem spread_read {p : ℕ} (v : Sheet p × Sheet p) : differences (spread v) = v := by
  apply Prod.ext <;> funext a j <;> simp [differences, spread]

theorem read_spread {p : ℕ} (X : Grid p) (h : anti X) : spread (differences X) = X := by
  have ha : ∀ i j, X i (true,j) = -X i (false,j) := h
  apply Matrix.ext
  rintro ⟨s,a⟩ ⟨t,j⟩
  cases s <;> cases t <;> simp [spread, differences, ha]

theorem differences_add {p : ℕ} (X Y : Grid p) :
    differences (X + Y) = differences X + differences Y := by
  apply Prod.ext <;> funext a j <;> simp [differences] <;> ring

theorem differences_scale {p : ℕ} (r : ℝ) (X : Grid p) :
    differences (r • X) = r • differences X := by
  apply Prod.ext <;> funext a j <;> simp [differences, smul_eq_mul] <;> ring

variable {p : ℕ} [Fact p.Prime]

/-- Antisymmetric velocity arrays whose differences satisfy the mixed equations. -/
@[expose] def minus (p : ℕ) [Fact p.Prime] : Submodule ℝ (Grid p) where
  carrier := {X | anti X ∧ differences X ∈ cross p}
  zero_mem' := by
    refine ⟨?_, ?_⟩
    · intro i j
      simp
    · have h : differences (0 : Grid p) = 0 := by
        apply Prod.ext <;> funext a j <;> simp [differences]
      rw [h]
      exact (cross p).zero_mem
  add_mem' := by
    intro X Y hx hy
    refine ⟨?_, ?_⟩
    · intro i j
      rw [Matrix.add_apply, Matrix.add_apply, hx.1 i j, hy.1 i j]
      ring
    · rw [differences_add]
      exact (cross p).add_mem hx.2 hy.2
  smul_mem' := by
    intro t X hx
    refine ⟨?_, ?_⟩
    · intro i j
      rw [Matrix.smul_apply, Matrix.smul_apply, hx.1 i j, smul_neg]
    · rw [differences_scale]
      exact (cross p).smul_mem t hx.2

theorem minus_iff (X : Grid p) : X ∈ minus p ↔ anti X ∧ tangent X := by
  constructor
  · intro h
    exact ⟨h.1, (anti_iff X h.1).mpr h.2⟩
  · intro h
    exact ⟨h.1, (anti_iff X h.1).mp h.2⟩

/-- Identify the antisymmetric component with a compatible pair of difference arrays. -/
@[expose] def minusChart (p : ℕ) [Fact p.Prime] : minus p ≃ₗ[ℝ] cross p where
  toFun X := ⟨differences X.val, X.property.2⟩
  invFun v := ⟨spread v.val, spread_anti v.val, by
    rw [spread_read]
    exact v.property⟩
  left_inv X := Subtype.ext (read_spread X.val X.property.1)
  right_inv v := Subtype.ext (spread_read v.val)
  map_add' X Y := Subtype.ext (differences_add X.val Y.val)
  map_smul' t X := Subtype.ext (differences_scale t X.val)

/-- Express antisymmetric tangent velocities as Fourier arrays satisfying both reflection rules. -/
def actualMixed (p : ℕ) [Fact p.Prime] : minus p ≃ₗ[ℝ] Physical.mixed (ZMod p) :=
  (minusChart p).trans (transfer p)

end BHT10.Fourier
