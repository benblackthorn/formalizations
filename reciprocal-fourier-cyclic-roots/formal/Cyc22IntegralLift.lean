module

public import Cyc22IntegralCramer

/-! A unit leading coefficient and every residual, after arbitrary parameter substitution. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

open Polynomial

theorem at_origin {t : F[X]} (ht : X ∣ t) (P : ℤ[X]) :
    (atInt t P).coeff 0 = atInt (0 : F) P := by
  let f : F[X] →+* F := constantCoeff
  have hX : f X = 0 := by
    change (X : F[X]).coeff 0 = 0
    simp
  have he : f t = 0 := by
    obtain ⟨U, hu⟩ := ht
    rw [hu, map_mul, hX, zero_mul]
  change f (atInt t P) = _
  rw [map_atInt, he]

namespace Table

variable {I S : Type} [Fintype I] [DecidableEq I]

theorem pivot_unit {T : Table I S} {e : I → S} (hp : T.solitary e)
    {t : F[X]} (ht : X ∣ t) : (atInt t (T.square e).det).coeff 0 ≠ 0 := by
  rw [at_origin ht, RingHom.map_det]
  exact det_live hp

theorem lift_rows {T : Table I S} {e : I → S} {q : C22ProjectiveRoot}
    (hp : T.solitary e) (hd : T.dependent q) {t : F[X]} (ht : X ∣ t) :
    ∃ (b : F[X]) (v : I → F[X]), b.coeff 0 ≠ 0 ∧
      ∀ s, X ^ 10 ∣ b * atInt t (T.high s) + ∑ i, atInt t (T.body s i) * v i := by
  refine ⟨atInt t (T.square e).det, fun i => atInt t (T.signed e i), pivot_unit hp ht, ?_⟩
  intro s
  have h := substitute q (clean hp hd s) ht
  simpa only [residual, map_add, map_mul, map_sum] using h

end Table

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
