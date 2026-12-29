module

public import BHT10PrimeBand

public section

/- Two complementary submodules in the actual real matrix space. -/
noncomputable section

namespace BHT10.Fourier

variable {p : ℕ} [Fact p.Prime]

theorem row_add (X Y : Grid p) (i k : Axis p) :
    row (X+Y) i k = row X i k + row Y i k := by
  unfold row
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  simp only [summand, Matrix.add_apply, Complex.ofReal_add]
  ring

theorem row_scale (t : ℝ) (X : Grid p) (i k : Axis p) :
    row (t • X) i k = (t : ℂ) * row X i k := by
  unfold row
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  simp only [summand, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

/-- Real vector space of tangent velocities of the prime inversion seed. -/
@[expose] def full (p : ℕ) [Fact p.Prime] : Submodule ℝ (Grid p) where
  carrier := {X | tangent X}
  zero_mem' := by
    intro i k _
    simp [row, summand]
  add_mem' := by
    intro X Y hx hy i k e
    rw [row_add, hx i k e, hy i k e, zero_add]
  smul_mem' := by
    intro t X hx i k e
    rw [row_scale, hx i k e, mul_zero]

/-- Paired columns of the velocity matrix agree in every row. -/
@[expose] def evenCols {p : ℕ} (X : Grid p) : Prop :=
  ∀ i j, X i (true,j) = X i (false,j)

/-- Subspace of tangent velocities invariant under interchanging the column blocks. -/
def plus (p : ℕ) [Fact p.Prime] : Submodule ℝ (Grid p) where
  carrier := {X | evenCols X ∧ X ∈ full p}
  zero_mem' := ⟨by intro i j; rfl, (full p).zero_mem⟩
  add_mem' := by
    intro X Y hx hy
    refine ⟨?_, (full p).add_mem hx.2 hy.2⟩
    intro i j
    rw [Matrix.add_apply, Matrix.add_apply, hx.1 i j, hy.1 i j]
  smul_mem' := by
    intro t X hx
    refine ⟨?_, (full p).smul_mem t hx.2⟩
    intro i j
    rw [Matrix.smul_apply, Matrix.smul_apply, hx.1 i j]

theorem plus_iff (X : Grid p) : X ∈ plus p ↔ evenCols X ∧ ∀ s, strip (sums X s) := by
  constructor
  · intro h
    exact ⟨h.1, ((tangent_split X).mp h.2).1⟩
  · rintro ⟨h, hs⟩
    have h0 : differences X = 0 := by
      have e : ∀ i j, X i (true,j) = X i (false,j) := h
      apply Prod.ext <;> funext a j <;> simp [differences, e]
    exact ⟨h, (tangent_split X).mpr ⟨hs, by rw [h0]; exact (cross p).zero_mem⟩⟩

/-- Repeat each paired-column average in both column blocks. -/
def halfSum {p : ℕ} (X : Grid p) : Grid p := Matrix.of fun i c =>
  (X i (false,c.2) + X i (true,c.2)) / 2

theorem halves {p : ℕ} (X : Grid p) : halfSum X + spread (differences X) = X := by
  apply Matrix.ext
  rintro ⟨s,a⟩ ⟨t,j⟩
  cases s <;> cases t <;> simp [halfSum, spread, differences] <;> ring

/-- Recover the antisymmetric tangent component from the two arrays of differences. -/
def oddPart (X : full p) : minus p :=
  (minusChart p).symm ⟨differences X.val, ((tangent_split X.val).mp X.property).2⟩

theorem odd_read (X : full p) : (oddPart X).val = spread (differences X.val) := by rfl

/-- Remove the antisymmetric part to obtain the symmetric tangent component. -/
def evenPart (X : full p) : plus p := by
  have hm : (oddPart X).val ∈ full p :=
    ((minus_iff _).mp (oddPart X).property).2
  have e : halfSum X.val = X.val - (oddPart X).val := by
    calc
      _ = (halfSum X.val + (oddPart X).val) - (oddPart X).val :=
        (add_sub_cancel_right _ _).symm
      _ = _ := by rw [odd_read, halves]
  refine ⟨halfSum X.val, ?_, ?_⟩
  · intro i j
    rfl
  · rw [e]
    exact (full p).sub_mem X.property hm

/-- Add symmetric and antisymmetric tangent components to recover a full tangent vector. -/
def join (y : plus p × minus p) : full p :=
  ⟨y.1.val + y.2.val, (full p).add_mem y.1.property.2
    (((minus_iff _).mp y.2.property).2)⟩

private theorem even_join (y : plus p × minus p) : halfSum (join y).val = y.1.val := by
  have h : evenCols y.1.val := y.1.property.1
  have k : anti y.2.val := y.2.property.1
  apply Matrix.ext
  rintro i ⟨t,j⟩
  change (y.1.val i (false,j) + y.2.val i (false,j) +
    (y.1.val i (true,j) + y.2.val i (true,j))) / 2 = y.1.val i (t,j)
  cases t <;> rw [h i j, k i j] <;> ring

private theorem odd_join (y : plus p × minus p) : (oddPart (join y)).val = y.2.val := by
  have e := halves (join y).val
  rw [even_join] at e
  have f : y.1.val + (oddPart (join y)).val = y.1.val + y.2.val := e
  exact add_left_cancel f

/-- Direct decomposition of the real tangent space by column-block parity. -/
def combine (p : ℕ) [Fact p.Prime] : (plus p × minus p) ≃ₗ[ℝ] full p where
  toFun := join
  invFun X := (evenPart X, oddPart X)
  left_inv y := Prod.ext (Subtype.ext (even_join y)) (Subtype.ext (odd_join y))
  right_inv X := Subtype.ext (halves X.val)
  map_add' x y := by
    apply Subtype.ext
    change (x.1.val + y.1.val) + (x.2.val + y.2.val) =
      (x.1.val + x.2.val) + (y.1.val + y.2.val)
    exact add_add_add_comm _ _ _ _
  map_smul' t x := Subtype.ext (smul_add t x.1.val x.2.val).symm

end BHT10.Fourier
