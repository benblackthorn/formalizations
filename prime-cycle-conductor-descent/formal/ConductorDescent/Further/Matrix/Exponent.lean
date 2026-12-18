module

public import ConductorDescent.Statements.ComparisonMatrices
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Find

/-!
# The least positive annihilator

A set of positive annihilators with a member has a least member.
Closure under subtraction and scaling makes it a divisor of all the others.
-/

public section

namespace ConductorDescent.Further.Minors

variable {h n d e : ℕ} [NeZero h] {M : Comparisons h n}


theorem im_sub {u v : Fin n → ℤ} (hu : InComparisonImage M u) (hv : InComparisonImage M v) :
    InComparisonImage M (fun i => u i - v i) := by
  obtain ⟨x, hx, ex⟩ := hu
  obtain ⟨y, hy, ey⟩ := hv
  refine ⟨x-y, fun b => by simp [hx, hy], fun i => ?_⟩
  simp only [← ex, ← ey]
  simp only [incidenceValue, Pi.sub_apply]
  ring

theorem im_mul {u : Fin n → ℤ} (hu : InComparisonImage M u) (a : ℤ) :
    InComparisonImage M (fun i => a * u i) := by
  obtain ⟨x, hx, ex⟩ := hu
  refine ⟨fun b j => a * x b j, fun b => by simp [hx], fun i => ?_⟩
  simp only [← ex, incidenceValue, mul_sub]

theorem minimal {e : ℕ} (positive : 0 < e) (kill : KillsComparisonTorsion M e) :
    ∃ d, IsSmithExponent M d := by
  classical
  have h : ∃ d, 0 < d ∧ KillsComparisonTorsion M d := ⟨e, positive, kill⟩
  exact ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2,
    fun _ pos good => Nat.find_min' h ⟨pos, good⟩⟩

theorem divides (smith : IsSmithExponent M d) (kill : KillsComparisonTorsion M e) : d ∣ e := by
  have rem : KillsComparisonTorsion M (e % d) := by
    intro y hy
    have h := im_sub (kill y hy) (im_mul (smith.2.1 y hy) (↑(e / d) : ℤ))
    have eq : (↑(e % d) : ℤ) = e - (↑(e / d) : ℤ) * d := by
      rw [Nat.mod_eq_sub_mul_div, Nat.cast_sub (Nat.mul_div_le e d), Nat.cast_mul, mul_comm]
    simpa only [eq, sub_mul, mul_assoc] using h
  apply Nat.dvd_of_mod_eq_zero
  by_contra nz
  exact (Nat.not_lt.mpr (smith.2.2 _ (Nat.pos_of_ne_zero nz) rem)) (Nat.mod_lt e smith.1)

end ConductorDescent.Further.Minors
