module

public import BHT10InversionStatement

public import BHT10PrimeCross

public section

/- Exact (top,bottom) × (left,right) ordering of the printed square.
   The full row equations are restricted here only to the minus summand. -/
noncomputable section
open scoped ComplexConjugate

namespace BHT10.Fourier

export BHT10Inversion (Axis)

/-- Prime inversion seed in physical order with a sign change in the lower-right block. -/
@[expose] def seed (p : ℕ) : Matrix (Axis p) (Axis p) ℂ := Matrix.of fun i c =>
  if i.1 then
    if c.1 then -mark (i.2 * c.2⁻¹) else mark (i.2 * c.2⁻¹)
  else mark (i.2 * c.2)

/-- Real velocity grid with two row blocks and two column blocks of prime size. -/
abbrev Grid (p : ℕ) := Matrix (Axis p) (Axis p) ℝ

/-- Differences between the column blocks in each of the two row blocks. -/
@[expose] def differences {p : ℕ} (X : Grid p) : Sheet p × Sheet p :=
  (fun a j => X (false,a) (false,j) - X (false,a) (true,j),
   fun b j => X (true,b) (false,j) - X (true,b) (true,j))

/-- The velocities in paired columns are negatives of one another. -/
@[expose] def anti {p : ℕ} (X : Grid p) : Prop :=
  ∀ i j, X i (true,j) = -X i (false,j)

variable {p : ℕ} [Fact p.Prime]

/-- Contribution of a single column to the linearized equation for two seed rows. -/
@[expose] def summand (X : Grid p) (i k c : Axis p) : ℂ :=
  seed p i c * conj (seed p k c) * ((X i c : ℂ) - (X k c : ℂ))

/-- Full linearized inner product for the selected pair of rows. -/
@[expose] def row (X : Grid p) (i k : Axis p) : ℂ := ∑ c, summand X i k c

/-- Vanishing of the linearized inner products of all distinct row pairs. -/
@[expose] def tangent (X : Grid p) : Prop := ∀ i k, i ≠ k → row X i k = 0

theorem bit_sum (f : Bool → ℂ) : (∑ t, f t) = f false + f true := by
  rw [show (Finset.univ : Finset Bool) = {false, true} by decide,
    Finset.sum_insert (by decide : false ∉ ({true} : Finset Bool)), Finset.sum_singleton]

theorem row_split (X : Grid p) (i k : Axis p) :
    row X i k = ∑ j : ZMod p, (summand X i k (false,j) + summand X i k (true,j)) := by
  rw [row, Fintype.sum_prod_type, bit_sum, Finset.sum_add_distrib]

theorem row_swap (X : Grid p) (i k : Axis p) : row X k i = -conj (row X i k) := by
  simp only [row, map_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro c _
  simp only [summand, map_mul, map_sub, starRingEnd_self_apply, Complex.conj_ofReal]
  ring

theorem row_mixed (X : Grid p) (a b : ZMod p) :
    row X (false,a) (true,b) = ∑ j : ZMod p, mark (a * j - b * j⁻¹) *
      (((differences X).1 a j : ℂ) - ((differences X).2 b j : ℂ)) := by
  rw [row_split]
  apply Finset.sum_congr rfl
  intro j _
  simp [summand, seed, differences, map_neg, mark_conj, sub_eq_add_neg, mark_add]; ring

theorem row_same (X : Grid p) (h : anti X) (s : Bool) (a b : ZMod p) :
    row X (s,a) (s,b) = 0 := by
  rw [row_split]
  apply Finset.sum_eq_zero
  intro j _
  have ha : ∀ i j, X i (true,j) = -X i (false,j) := h
  cases s <;> simp [summand, seed, ha, map_neg] <;> ring

theorem all_mixed (X : Grid p) :
    (∀ i k : Axis p, i.1 ≠ k.1 → row X i k = 0) ↔ differences X ∈ cross p := by
  change _ ↔ valid (differences X).1 (differences X).2
  constructor
  · intro h a b
    exact (row_mixed X a b).symm.trans (h (false,a) (true,b) (by simp))
  · intro h i k e
    rcases i with ⟨s,a⟩
    rcases k with ⟨t,b⟩
    cases s <;> cases t
    · exact (e rfl).elim
    · exact (row_mixed X a b).trans (h a b)
    · have z := (row_mixed X b a).trans (h b a)
      rw [row_swap, z, map_zero, neg_zero]
    · exact (e rfl).elim

theorem anti_iff (X : Grid p) (hx : anti X) : tangent X ↔ differences X ∈ cross p := by
  rw [← all_mixed]
  constructor
  · intro h i k he
    exact h i k (fun t => he (congrArg Prod.fst t))
  · intro h i k _
    by_cases he : i.1 = k.1
    · rcases i with ⟨s,a⟩
      rcases k with ⟨t,b⟩
      change s = t at he
      subst t
      exact row_same X hx s a b
    · exact h i k he

end BHT10.Fourier
