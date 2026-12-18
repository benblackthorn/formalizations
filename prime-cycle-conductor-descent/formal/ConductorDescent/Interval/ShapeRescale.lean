module

public import ConductorDescent.Interval.ShapeWindow

/-!
# Recover the coefficients after rescaling

A nonzero multiplier below the prime has a Bézout inverse on the
generated subgroup. Applying it to one chosen preimage of the
generator recovers all six original labels.
-/

public section

namespace ConductorDescent.Interval.Shape

universe u v

open Boundary Finset Labels Motion ConductorDescent.Interval.Basis
open scoped Classical

variable {k p q : ℕ} {x : Label k} {f : Place → Label k} {v : Place → ℤ}

theorem rescale (qp : q.Prime) (ord : addOrderOf x = q) (lift : ∃ u, p • u = x)
    (hit : ∀ i, q • f i = 0) {c : ℕ} (pos : 0 < c) (lt : c < q)
    (small : ∀ e, 2 * |edge v e| < (q : ℤ)) (eq : ∀ i, v i • x = (c : ℤ) • f i) :
    Spanned p f := by
  obtain ⟨u, hu⟩ := lift
  have cop : Nat.Coprime c q := (qp.coprime_iff_not_dvd.mpr
    (fun dv => lt.not_ge (Nat.le_of_dvd pos dv))).symm
  have cg : Int.gcd (c : ℤ) (q : ℤ) = 1 := by
    rw [Int.gcd_eq_natAbs, Int.natAbs_natCast, Int.natAbs_natCast]
    exact cop.gcd_eq_one
  obtain ⟨m, n, inv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr cg
  refine ⟨Unit, inferInstance, fun _ => v, fun _ => m • u, fun _ => window ord small eq,
    fun i => ?_⟩
  rw [Fintype.sum_unique, smul_comm p, smul_comm p, hu, smul_comm, eq]
  have h := congrArg (fun d : ℤ => d • f i) inv
  simpa only [add_smul, mul_zsmul, natCast_zsmul, hit, smul_zero, add_zero, one_smul] using h

/-- A centered representative of a nonnegative integer modulo the prime. -/
@[expose]
def centered (q n : ℕ) : ℤ :=
  if 2 * (n % q) < q then (n % q : ℕ) else (n % q : ℕ) - (q : ℤ)

theorem centered_smul (ord : addOrderOf x = q) (n : ℕ) :
    centered q n • x = (n : ℤ) • x := by
  rw [residue ord]
  unfold centered
  split
  · rw [Int.natCast_emod, Int.emod_emod]
  rw [Int.natCast_emod, Int.sub_emod_right, Int.emod_emod]

end ConductorDescent.Interval.Shape
