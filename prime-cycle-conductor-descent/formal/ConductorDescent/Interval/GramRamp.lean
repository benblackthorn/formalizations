module

public import ConductorDescent.Interval.GramPeel
import Mathlib.Tactic.Ring

/-!
# The integral ramp along an arm

For an arm of length k, put coefficients k down to one starting
at the attachment. The resulting vector has norm k(k+1) and
pairs with its parent to −k.
-/

public section

namespace ConductorDescent.Interval.Gram

universe u

open Finset
open scoped Classical

variable {I : Type u} [Fintype I]

namespace Data

/-- The four properties of a ramp needed at a branch. -/
@[expose]
def Ramp (A : Data I) (u z : V I) (T : Finset (V I)) (v : V I) : Prop :=
  (∀ y, (∀ w ∈ T, A.B y w = 0) → A.B y v = 0) ∧
    0 ≤ A.B u v ∧ A.B z v = -(T.card : ℤ) ∧ A.B v v = T.card * ((T.card : ℤ) + 1)

variable {A : Data I} {u z x v : V I} {S T : Finset (V I)}

private theorem Arm.ramp_step (a : A.Arm S z T x) (s : A.Simple u S)
    (tail : A.Ramp u x (T.erase x) v) : A.Ramp u z T ((T.card : ℤ) • x + v) := by
  have vanish : A.B z v = 0 := by
    apply tail.1
    intro y hy
    obtain ⟨ne, yt⟩ := mem_erase.mp hy
    rcases s.edge a.parent (a.sub yt) (fun e => a.out (e.symm ▸ yt)) with h | h
    · exact h
    have mem : y ∈ A.nbr T z := mem_nbr.mpr ⟨yt, h⟩
    rw [a.link] at mem
    exact (ne (mem_singleton.mp mem)).elim
  have xs := a.sub a.start.1
  refine ⟨fun w eq => ?_, ?_, ?_, ?_⟩
  · rw [map_add, map_smul, eq _ a.start.1, smul_zero, zero_add]
    exact tail.1 _ (fun y hy => eq y (mem_of_mem_erase hy))
  · rw [map_add, map_smul, smul_eq_mul]
    exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) (s.above xs).le) tail.2.1
  · rw [map_add, map_smul, smul_eq_mul, a.start.2, vanish, add_zero, mul_neg_one]
  · rw [A.norm_add]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, s.norm xs, tail.2.2.1, tail.2.2.2]
    rw [a.size, Nat.cast_add, Nat.cast_one]
    ring

theorem Arm.ramp (a : A.Arm S z T x) (s : A.Simple u S) :
    ∃ v, A.Ramp u z T v := by
  induction T using Finset.strongInductionOn generalizing z x with
  | _ T ih =>
    by_cases h : (T.erase x).Nonempty
    · obtain ⟨y, b⟩ := a.peel s h
      obtain ⟨v, hv⟩ := ih _ (erase_ssubset a.start.1) b
      exact ⟨_, a.ramp_step s hv⟩
    have tail : A.Ramp u x (T.erase x) 0 := by
      rw [not_nonempty_iff_eq_empty.mp h]
      simp [Ramp]
    exact ⟨_, a.ramp_step s tail⟩

theorem Ramp.orthogonal {U : Finset (V I)} {w : V I}
    (hv : A.Ramp u z T v) (hw : A.Ramp u z U w)
    (s : A.Simple u S) (a : A.Arm S z T x)
    {y : V I} (b : A.Arm S z U y) (dis : Disjoint T U) : A.B v w = 0 := by
  apply hw.1
  intro t ht
  rw [A.symm]
  exact hv.1 t (fun _ hy => a.outside s (b.sub ht)
    (fun h => disjoint_left.mp dis h ht) (fun e => b.out (e ▸ ht)) hy)

end Data

end ConductorDescent.Interval.Gram
