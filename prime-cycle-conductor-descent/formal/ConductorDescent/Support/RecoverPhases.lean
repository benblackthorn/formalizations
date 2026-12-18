module

public import ConductorDescent.Statements.FreeCoordinates
import ConductorDescent.Support.FreeBasis
import ConductorDescent.Boundary.Roots

/-!
# Recovering each phase from the two rows

A dual coordinate gives exponents for a product over slots. Every
unmarked slot occurs in the physical row, and the marked slot has
factor one. This product recovers the parameter.
-/

public section

namespace ConductorDescent.Slot

universe u

variable {G : Type u} {h s k r : ℕ}
variable {C : Book G h} {L : LagBook G h} {P : OrderedRows G}
variable {X : Fin s → Values h ℤ} {z : Fin s → ℂ}

/-- The multiplier on one slot. -/
@[expose] noncomputable def factor (X : Fin s → Values h ℤ) (z : Fin s → ℂ)
    (b : Bool) (j : Fin h) : ℂ := ∏ i, z i ^ X i b j

theorem factor_unit (unit : ∀ i, ‖z i‖ = 1) (b : Bool) (j : Fin h) :
    ‖factor X z b j‖ = 1 := by simp [factor, norm_prod, norm_zpow, unit]

theorem varied (b : Bool) (x : G) :
    row (vary C P X z) b x = row P b x * factor X z b (C b (some x)) := by
  cases b <;> rfl

/-- Every slot, including the mark, occurs in a completed row. -/
theorem Partition.onto {I : Type u} {W : I → ℂ} {c : I → Fin h}
    (p : Partition r W c) (j : Fin h) : ∃ i, c i = j := by
  obtain ⟨_, _, e, eq⟩ := p
  exact ⟨_, (eq j ⟨1, one_pow r⟩).1⟩

variable [Group G]

theorem unchanged [NeZero h] (B : FreeBasis C L X) (z : Fin s → ℂ) (b : Bool) :
    factor X z b 0 = 1 := by
  simp [factor, fun i => (B.1 i).1 b]

private def point (p : Bool × Fin h) : Values h ℤ :=
  fun b i => if (b, i) = p then 1 else 0

private theorem expansion (x : Values h ℤ) (a : Values h ℤ →ₗ[ℤ] Fin s → ℤ)
    (j : Fin s) : ∑ p : Bool × Fin h, x p.1 p.2 * a (point p) j = a x j := by
  have e : ∑ p : Bool × Fin h, x p.1 p.2 • point p = x := by
    funext b i
    simp [Finset.sum_apply, point]
  simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
    congrArg (fun u => a u j) e

private theorem powers {I : Type} (f : I → ℤ) {w : ℂ} (hw : w ≠ 0) (T : Finset I) :
    ∏ i ∈ T, w ^ f i = w ^ ∑ i ∈ T, f i := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert x T hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add₀ hw]

private theorem recover (a : Values h ℤ →ₗ[ℤ] Fin s → ℤ)
    (dual : ∀ i j, a (X i) j = if i = j then 1 else 0)
    (unit : ∀ i, ‖z i‖ = 1) (j : Fin s) :
    ∏ p : Bool × Fin h, factor X z p.1 p.2 ^ a (point p) j = z j := by
  simp only [factor, ← Finset.prod_zpow, ← zpow_mul]
  rw [Finset.prod_comm]
  have nz (i) : z i ≠ 0 := fun eq => by have := unit i; simp [eq] at this
  calc
    _ = ∏ i, z i ^ a (X i) j := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [powers _ (nz i), expansion]
    _ = z j := by
      rw [Finset.prod_eq_single j]
      · simp [dual]
      · intro i _ ne
        simp [dual, ne]
      · simp

theorem unique_phases [NeZero h] (hk : k ≠ 0) (R : Recorded k r P C) (B : FreeBasis C L X) :
    Set.InjOn (vary C P X) {z | ∀ i, ‖z i‖ = 1} := by
  intro z hz w hw eq
  have same (p : Bool × Fin h) : factor X z p.1 p.2 = factor X w p.1 p.2 := by
    obtain ⟨i, hi⟩ := (R p.1).2.2.onto p.2
    rw [← hi]
    cases i with
    | none => rw [(R p.1).2.1, unchanged B, unchanged B]
    | some x =>
      have e := congrArg (fun Q => row Q p.1 x) eq
      rw [varied, varied] at e
      exact mul_left_cancel₀ (Boundary.letter_ne_zero hk ((R p.1).1 x)) e
  obtain ⟨a, ha⟩ := B.dual
  funext j
  rw [← recover a ha hz j, ← recover a ha hw j]
  exact Finset.prod_congr rfl fun p _ => by rw [same p]

end ConductorDescent.Slot
