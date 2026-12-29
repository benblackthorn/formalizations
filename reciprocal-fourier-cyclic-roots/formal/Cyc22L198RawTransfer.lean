module

public import Cyc22L198RowMap

public section

namespace RF.CyclicRootRoles.At22.FixChart
open scoped BigOperators Classical
open Cyc22.LengthInterface (roster wave)
open Cyc22.LengthInterface.Erasure.Moving (fwd dual phase away Closure toClosure)
open Cyc22.LengthInterface.Erasure.Moving.Patch
  (Choice Row Poly varAt equation relationIdeal intoBefore rho After intoAfter base)
noncomputable section
variable {k : ↥(roster zeta)} {h w : G → ℂ} (c : Choice zeta k h w)

theorem cancelScalar {R : Type} [CommRing R] [Algebra ℂ R]
    (J : Ideal R) (a : ℂ) (ha : a ≠ 0) (p : R) :
    algebraMap ℂ R a * p ∈ J ↔ p ∈ J := by
  constructor
  · intro t
    have u := J.mul_mem_left (algebraMap ℂ R a⁻¹) t
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul] at u
  exact fun t => J.mul_mem_left _ t

theorem push_raw (p : Poly) (hp : p ∈ relationIdeal c) :
    stretch c p ∈ graph c := by
  have inc : relationIdeal c ≤ Ideal.comap (stretch c).toRingHom (graph c) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨r, rfl⟩
    change stretch c (equation c r) ∈ graph c
    rw [row_map, conditions_span]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨r, rfl⟩)
  exact inc hp

theorem pull_raw (p : Ambient) (hp : p ∈ graph c) :
    shrink c p ∈ relationIdeal c := by
  have inc : graph c ≤ Ideal.comap (shrink c).toRingHom (relationIdeal c) := by
    rw [conditions_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨r, rfl⟩
    change shrink c (conditions c r) ∈ relationIdeal c
    have t := congrArg (shrink c) (row_map c r)
    rw [left, map_mul, (shrink c).commutes] at t
    apply (cancelScalar (relationIdeal c) (gain c r) (gain_ne c r) _).mp
    rw [← t]
    exact Ideal.subset_span ⟨r, rfl⟩
  exact inc hp

theorem raw_iff (p : Poly) :
    stretch c p ∈ graph c ↔ p ∈ relationIdeal c := by
  constructor
  · intro hp
    have t := pull_raw c _ hp
    rwa [left] at t
  exact push_raw c p

theorem graph_iff (p : Ambient) :
    p ∈ graphClosure (speed c) c.L (.inl c.I) ↔
      ∃ n : ℕ, (epsVar * gVar)^n * p ∈ graph c := by
  let π := Ideal.Quotient.mkₐ ℂ (graph c)
  let K := Ideal.comap π.toRingHom (away (π (epsVar * gVar)))
  have read (u : Ambient) :
      u ∈ K ↔ ∃ n : ℕ, (epsVar * gVar)^n * u ∈ graph c := by
    change (∃ n : ℕ, π (epsVar * gVar) ^ n * π u = 0) ↔ _
    apply exists_congr
    intro n
    rw [← map_pow, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem
  constructor
  · intro hp
    have inc : graphClosure (speed c) c.L (.inl c.I) ≤ K := by
      apply Ideal.span_le.mpr
      exact fun u hu => (read u).mpr hu
    exact (read p).mp (inc hp)
  intro hp
  exact Ideal.subset_span hp

end
end RF.CyclicRootRoles.At22.FixChart
