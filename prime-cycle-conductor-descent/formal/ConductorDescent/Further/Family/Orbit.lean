module

public import ConductorDescent.Further.Family.Unit
import ConductorDescent.Interval.Restart

/-!
# An injective monomial family

One parameter suffices to connect two points of the same orbit. Divide out
the common factor of the exponents, or use the empty product if all vanish.
-/

public section

namespace ConductorDescent.Further.Family

open ConductorDescent.Interval

universe u

variable {G : Type u} {P : OrderedRows G} {U : SiteHeights G} [Group G] [Fintype G]

private theorem constant (h : UnitSolution P) : InUnitFamily P P := by
  let A : G → Fin 0 → ℤ := fun _ _ => 0
  have eq (z : Fin 0 → ℂ) : monomialPair P A A z = P := by simp [monomialPair]
  refine ⟨0, A, A, ?_, fun _ _ _ _ _ => Subsingleton.elim _ _, ?_⟩
  · exact fun z _ => (eq z).symm ▸ h
  · exact ⟨fun _ => 1, fun i => Fin.elim0 i, eq _⟩

/-- Every point on a rephased orbit occurs in an injectively indexed family. -/
theorem orbit (sol : ∀ z : ℂ, ‖z‖ = 1 → UnitSolution (rephase P U z))
    {z : ℂ} (hz : ‖z‖ = 1) : InUnitFamily P (rephase P U z) := by
  have start : UnitSolution P := by simpa [rephase] using sol 1 (by simp)
  rcases primitive U with ⟨a, b⟩ | ⟨d, V, hd, a, b, prim⟩
  · simpa [rephase, a, b] using constant start
  have scale (w : ℂ) : rephase P U w = rephase P V (w ^ d) := by
    simp only [rephase, a, b, zpow_mul, zpow_natCast]
  let A : G → Fin 1 → ℤ := fun x _ => V.1 x
  let B : G → Fin 1 → ℤ := fun x _ => V.2 x
  have eq (t : Fin 1 → ℂ) : monomialPair P A B t = rephase P V (t 0) := by
    simp only [monomialPair, Fin.prod_univ_one, A, B, rephase]
  refine ⟨1, A, B, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨w, hw, val⟩ := unit_root hd (ht 0)
    rw [eq, ← val, ← scale]
    exact sol w hw
  · intro x _ y hy e
    rw [eq, eq] at e
    have h := injective start.1 prim (hy 0) e
    funext j
    exact (congrArg x (Subsingleton.elim j 0)).trans
      (h.trans (congrArg y (Subsingleton.elim 0 j)))
  · exact ⟨fun _ => z ^ d, fun _ => by rw [norm_pow, hz, one_pow],
      (eq _).trans (scale z).symm⟩

theorem return_to_start (sol : ∀ z : ℂ, ‖z‖ = 1 → UnitSolution (rephase P U z))
    {z : ℂ} (hz : ‖z‖ = 1) : InUnitFamily (rephase P U z) P := by
  have shift (w : ℂ) (hw : ‖w‖ = 1) : UnitSolution (rephase (rephase P U z) U w) := by
    rw [rephase_mul]
    exact sol _ (by rw [norm_mul, hz, hw, one_mul])
  have e := orbit shift (z := z⁻¹) (by rw [norm_inv, hz, inv_one])
  have nz : z ≠ 0 := by intro h; simp [h] at hz
  rw [rephase_mul, mul_inv_cancel₀ nz] at e
  simpa [rephase] using e

end ConductorDescent.Further.Family
