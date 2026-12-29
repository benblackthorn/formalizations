module

public import Cyc22LengthTerms
public import Mathlib.RingTheory.Ideal.Quotient.Operations

public section

/- R is already the ring of moving equations, localized only at
   the chart denominators. Remove r-torsion before taking a fibre. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving
open scoped BigOperators Classical
open scoped Classical

variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

/-- Ideal of elements annihilated by some power of the chosen parameter. -/
@[expose] def away (r : R) : Ideal R where
  carrier := {x | ∃ n : ℕ, r^n*x = 0}
  zero_mem' := ⟨0,mul_zero _⟩
  add_mem' := by
    intro x y hx hy
    obtain ⟨n,hn⟩ := hx
    obtain ⟨m,hm⟩ := hy
    have a : r^(m+n)*x = 0 := by rw [pow_add,mul_assoc,hn,mul_zero]
    have b : r^(m+n)*y = 0 := by rw [Nat.add_comm,pow_add,mul_assoc,hm,mul_zero]
    exact ⟨m+n,by rw [mul_add,a,b,zero_add]⟩
  smul_mem' := by
    intro c x hx
    obtain ⟨n,hn⟩ := hx
    refine ⟨n,?_⟩
    change r^n*(c*x) = 0
    rw [mul_left_comm,hn,mul_zero]

/-- Quotient eliminating torsion supported on the parameter zero locus. -/
abbrev Closure (r : R) := R ⧸ away r

/-- Canonical projection to the quotient by parameter torsion. -/
abbrev toClosure (r : R) : R →ₐ[ℂ] Closure r :=
  Ideal.Quotient.mkₐ ℂ (away r)

theorem cleared (r x : R) : toClosure r x = 0 ↔ ∃ n : ℕ, r^n*x = 0 := by
  change Ideal.Quotient.mk (away r) x = 0 ↔ x ∈ away r
  exact Ideal.Quotient.eq_zero_iff_mem

theorem cancel_radial (r : R) (z : Closure r)
    (h : toClosure r r * z = 0) : z = 0 := by
  obtain ⟨x,hx⟩ := Ideal.Quotient.mkₐ_surjective (R₁:=ℂ) (away r) z
  change toClosure r x = z at hx
  rw [← hx,← map_mul] at h
  obtain ⟨n,hn⟩ := (cleared r (r*x)).mp h
  rw [← hx]
  exact (cleared r x).mpr ⟨n+1,by rw [pow_succ,mul_assoc,hn]⟩

/- In any dual-number algebra, take e equal to its nonzero ε and
   c the marked nonzero differential. The undivided row is blind. -/

end Cyc22.LengthInterface.Erasure.Moving
end
