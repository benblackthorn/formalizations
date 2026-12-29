module

public import Cyc22TwelveEightExcluded

/-! Two actual non-antipodal omitted offsets give a nontrivial fifth root fixing every sign. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.Eight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {U V : Shore} {X : Keys} {t h : F}

theorem Frame.offset_ne (fr : Frame U V X t h) (same : Same q V X t h)
    {x : F} (hx : x ∈ Xᶜ) : x - t ≠ 0 := by
  apply sub_ne_zero.mpr
  intro e
  exact Finset.mem_compl.mp hx (e.symm ▸ fr.minority_in same)

theorem square_ne {a b u : F} (p : b ≠ a) (n : b ≠ -a) (e : a * u = b) :
    u ^ 2 ≠ 1 := by
  intro eq
  have zero : (u - 1) * (u + 1) = 0 := by
    calc
      _ = u ^ 2 - 1 := by ring
      _ = 0 := by rw [eq, sub_self]
  rcases mul_eq_zero.mp zero with r | r
  · rw [sub_eq_zero.mp r, mul_one] at e
    exact p e.symm
  · rw [eq_neg_of_add_eq_zero_left r, mul_neg, mul_one] at e
    exact n e.symm

theorem Frame.stable (fr : Frame U V X t h) (same : Same q V X t h) :
    ∃ k : F, k ≠ 1 ∧ k ^ 5 = 1 ∧ ∀ r : F, shade V h (k * r) = shade V h r := by
  obtain ⟨x, hx, y, hy, p, n⟩ := fr.directions
  have ax := fr.offset_ne same hx
  have ay := fr.offset_ne same hy
  let u := (y - t) / (x - t)
  have e : (x - t) * u = y - t := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ ax
  have st (r : F) : shade V h (u * r) = shade V h r :=
    lifted_match (same x hx y hy) ax ay (by rw [← mul_assoc, e])
  refine ⟨u ^ 2, square_ne p n e, ?_, ?_⟩
  · have nz : u ≠ 0 := div_ne_zero ay ax
    rw [← pow_mul, Nat.mul_comm 2 5, pow_mul]
    simpa only [sub_zero] using Plane.square_fifth nz
  · intro r
    rw [pow_two, mul_assoc, st, st]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.Eight
