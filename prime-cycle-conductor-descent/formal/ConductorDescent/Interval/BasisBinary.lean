module

public import ConductorDescent.Interval.BasisFrame
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Expansion into incidence determinants

A prime divisor of a nonzero incidence determinant would give a nonzero
modular null vector. It suffices to be able to replace such a vector by
a nonzero integral one. Expansion then costs at most a factor of two
for each remaining difference of incidences.
-/

public section

namespace ConductorDescent.Interval.Basis

universe u v

open Boundary Finset Labels Motion Matrix
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {R : Row I → Prop}

/-- Transfer of homogeneous equations from modular to integer coordinates. -/
@[expose]
def Transfer (R : Row I → Prop) : Prop :=
  ∀ q : ℕ, ∀ x : I → ZMod q, x ≠ 0 → ∃ y : Row I, y ≠ 0 ∧
    ∀ r, R r → eval r x = 0 → eval r y = 0

theorem Transfer.unit (h : Transfer R) (M : Matrix I I ℤ) (rows : ∀ i, R (M i)) :
    M.det.natAbs ≤ 1 := by
  by_contra! large
  let q := M.det.natAbs.minFac
  have : Fact q.Prime := ⟨Nat.minFac_prime large.ne'⟩
  let f := Int.castRingHom (ZMod q)
  have singular : (f.mapMatrix M).det = 0 := by
    rw [← f.map_det]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (Int.natCast_dvd.mpr (Nat.minFac_dvd _))
  obtain ⟨x, nx, key⟩ := exists_mulVec_eq_zero_iff.mpr singular
  obtain ⟨y, ny, use⟩ := h q x nx
  apply ny
  apply eq_zero_of_mulVec_eq_zero (show M.det ≠ 0 by omega)
  ext i
  have eq : eval (M i) x = 0 := by
    change (∑ j, M i j • x j) = 0
    simp only [← Int.cast_smul_eq_zsmul (ZMod q), smul_eq_mul]
    exact congrFun key i
  change (∑ j, M i j * y j) = 0
  simpa only [eval, smul_eq_mul] using use _ (rows i) eq

theorem Transfer.bound (h : Transfer R) (M : Matrix I I ℤ) (F : Finset I)
    (rows : ∀ i, R (M i) ∨ i ∈ F ∧ ∃ s t, R s ∧ R t ∧ M i = s - t) :
    M.det.natAbs ≤ 2 ^ F.card := by
  induction F using Finset.induction_on generalizing M with
  | empty =>
    simpa using h.unit M (fun i => (rows i).resolve_right fun bad => notMem_empty i bad.1)
  | @insert i F hi ih =>
    have step {r : Row I} (hr : R r) :
        (M.updateRow i r).det.natAbs ≤ 2 ^ F.card := by
      apply ih
      intro j
      by_cases eq : j = i
      · exact Or.inl (by rwa [eq, updateRow_self])
      rw [updateRow_ne eq]
      simpa only [mem_insert, eq, false_or] using rows j
    rw [card_insert_of_notMem hi, pow_succ, Nat.mul_two]
    rcases rows i with one | ⟨_, s, t, rs, rt, eq⟩
    · simpa only [updateRow_eq_self] using (step one).trans (Nat.le_add_right _ (2 ^ F.card))
    conv_lhs => rw [← updateRow_eq_self M i, eq, replacement, eval_sub,
      ← replacement, ← replacement]
    exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (step rs) (step rt))

end ConductorDescent.Interval.Basis
