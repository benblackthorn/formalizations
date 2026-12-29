module

public import Cyc22L198Normalized
public import Cyc22EraseLinesFactor
public import Mathlib.RingTheory.Ideal.Span

public section

/- A marked selector on the full special fibre removes the last
   obstruction to evaluating the contracted graph at this mark. -/
namespace RF.CyclicRootRoles.At22.FixChart
open scoped BigOperators Classical
open Cyc22.LengthInterface (roster wave)
open Cyc22.LengthInterface.Erasure.Moving
  (away Closure toClosure parameterIdeal specialize parameter_zero)
open Cyc22.LengthInterface.Erasure.Moving.Patch
  (Choice Site Poly varAt relationIdeal intoBefore rho After intoAfter coord base radial)
open Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer.Residue (Selects)
noncomputable section
variable {k : ↥(roster zeta)} {h w : G → ℂ} (c : Choice zeta k h w)

/-- Special fibre of the moving erasure patch before the change of coordinates. -/
abbrev Old := Cyc22.LengthInterface.Erasure.Moving.Patch.special c

/-- Specialization at the base parameter of the chosen patch. -/
abbrev residue : After c →ₐ[ℂ] Old c := specialize (base c)

theorem raw_preimage (x : After c) : ∃ u, intoAfter c u = x := by
  obtain ⟨b, hb⟩ := Ideal.Quotient.mkₐ_surjective (R₁ := ℂ) (away (rho c)) x
  obtain ⟨u, hu⟩ := Ideal.Quotient.mkₐ_surjective (R₁ := ℂ) (relationIdeal c) b
  change toClosure (rho c) b = x at hb
  change intoBefore c u = b at hu
  refine ⟨u, ?_⟩
  change toClosure (rho c) (intoBefore c u) = x
  rw [hu, hb]

theorem residue_preimage (e : Old c) : ∃ E, residue c E = e :=
  Ideal.Quotient.mkₐ_surjective (R₁ := ℂ) (parameterIdeal (base c)) e

theorem residue_zero (x : After c) :
    residue c x = 0 ↔ ∃ b, x = base c * b := by
  change Ideal.Quotient.mk (parameterIdeal (base c)) x = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, parameterIdeal, Ideal.mem_span_singleton]; rfl

theorem cancel_radial (n : ℕ) (x : After c)
    (hx : (radial c)^n * x = 0) : x = 0 := by
  obtain ⟨u, rfl⟩ := raw_preimage c x
  change (intoAfter c (varAt .radial))^n * intoAfter c u = 0 at hx
  rw [← map_pow, ← map_mul, radial_kernel] at hx
  obtain ⟨l, hl⟩ := hx
  apply (radial_kernel c u).mpr
  refine ⟨l+n, ?_⟩
  rwa [pow_add, mul_assoc]

variable {p : Old c →ₐ[ℂ] ℂ} {e : Old c}

theorem clear_mark (site : Site c p) (sel : Selects (c := c) p e)
    (E : After c) (he : residue c E = e)
    (x : After c) (n : ℕ) (hx : (base c)^n * x = 0) :
    E^n * x = 0 := by
  have hr : p (residue c (radial c)) = 0 := site.markR
  have van : residue c (radial c * E) = 0 := by
    rw [map_mul, he, mul_comm, sel.2.2, hr, map_zero, mul_zero]
  obtain ⟨b, hb⟩ := (residue_zero c _).mp van
  apply cancel_radial c n
  rw [← mul_assoc, ← mul_pow, hb, mul_pow, mul_comm ((base c)^n), mul_assoc, hx, mul_zero]

theorem no_lost_mark (site : Site c p) (sel : Selects (c := c) p e)
    (x : After c) (hx : x ∈ away (base c)) : p (residue c x) = 0 := by
  obtain ⟨E, he⟩ := residue_preimage c e
  obtain ⟨n, hn⟩ := hx
  have out := congrArg p (congrArg (residue c) (clear_mark c site sel E he x n hn))
  simpa only [map_mul, map_pow, he, map_zero, sel.1, one_pow, one_mul] using out

theorem descended (site : Site c p) (sel : Selects (c := c) p e) :
    ∃! f : Closure (base c) →ₐ[ℂ] ℂ,
      ∀ x, f (toClosure (base c) x) = p (residue c x) := by
  let r := p.comp (residue c)
  have kill : ∀ x ∈ away (base c), r x = 0 := no_lost_mark c site sel
  let f := Ideal.Quotient.liftₐ (away (base c)) r kill
  have act (x : After c) : f (toClosure (base c) x) = p (residue c x) :=
    DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp (away (base c)) r kill) x
  refine ⟨f, act, ?_⟩
  intro g hg
  apply DFunLike.ext
  intro y
  obtain ⟨x, hx⟩ := Ideal.Quotient.mkₐ_surjective (R₁ := ℂ) (away (base c)) y
  change toClosure (base c) x = y at hx
  rw [← hx, hg, act]

end
end RF.CyclicRootRoles.At22.FixChart
