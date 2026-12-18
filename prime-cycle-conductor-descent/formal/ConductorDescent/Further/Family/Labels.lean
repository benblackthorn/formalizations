module

public import ConductorDescent.Statements.Cycles
public import ConductorDescent.Boundary.Roots

/-!
# The mark and the phase of a completed cycle

The r-th power of a letter is constant on its cycle. Relabel the cycles so
that zero is the slot containing the added one and give that slot exponent
zero. Distinct slots may have the same phase.
-/

public section

namespace ConductorDescent.Further.Family

open Boundary

universe u

variable {G : Type u} {h k r L : ℕ}

theorem labels [NeZero h] (hk : k ≠ 0) {A : G → ℂ} (row : IsRow k A)
    (split : SplitsIntoCycles h r (completedRow A)) :
    ∃ (c : Option G → Fin h) (x : Fin h → ℤ), c none = 0 ∧ x 0 = 0 ∧
      ∀ i, completedRow A i ^ r = (root k ^ r) ^ x (c i) := by
  let : NeZero k := ⟨hk⟩
  obtain ⟨a, _, e, val⟩ := split
  let σ := Equiv.swap (e.symm none).1 (0 : Fin h)
  let c := fun i => σ (e.symm i).1
  have mark : c none = 0 := Equiv.swap_apply_left _ _
  have eq (i : Option G) : completedRow A i ^ r = a (σ.symm (c i)) ^ r := by
    dsimp only [c]
    rw [Equiv.symm_apply_apply]
    obtain ⟨⟨j, z⟩, rfl⟩ := e.surjective i
    rw [val, Equiv.symm_apply_apply, mul_pow, z.property, mul_one]
  have exp (j : Fin h) : ∃ y : ℤ, a j ^ r = (root k ^ r) ^ y := by
    let o : ↥(roots r) := ⟨1, one_pow r⟩
    have letter : completedRow A (e (j, o)) ^ k = 1 := by
      cases e (j, o) with
      | none => exact one_pow k
      | some x => exact row x
    rw [val, show (o : ℂ) = 1 from rfl, mul_one] at letter
    obtain ⟨m, _, he⟩ := (root_primitive k hk).eq_pow_of_pow_eq_one letter
    exact ⟨m, by rw [zpow_natCast, ← he, ← pow_mul, ← pow_mul, Nat.mul_comm]⟩
  choose y hy using exp
  refine ⟨c, fun i => if i = 0 then 0 else y (σ.symm i), mark, by simp, fun i => ?_⟩
  rw [eq]
  dsimp only
  split
  · rename_i h0
    rw [h0, ← mark, ← eq, zpow_zero]
    exact one_pow r
  · exact hy _

end ConductorDescent.Further.Family
