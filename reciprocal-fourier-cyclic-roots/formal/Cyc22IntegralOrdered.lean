module

public import Cyc22IntegralLeading

/-! The actual two-shore integral matrix and its fixed four-plus/two-minus pivot. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

open Polynomial

/-- Six supplied entries indexed in their given order. -/
@[expose] def six {R : Type} (a b c d e f : R) (i : Fin 6) : R :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f

variable {U V : Keys}

/-- Polynomial table whose rows are evaluations at the eight signed sites. -/
@[expose] noncomputable def ordered (u : IntegralDual U) (v : IntegralDual V)
    (Q : Quad) : Table (Fin 6) Side where
  body s := six (row u 1 (Q.site s)) (row u 2 (Q.site s))
    (row u 3 (Q.site s)) (row u 4 (Q.site s))
    (C (sign s) * row v 1 (Q.site s)) (C (sign s) * row v 2 (Q.site s))
  high s := row u 5 (Q.site s)

/-- Six weights multiplied by the corresponding dual scale factors. -/
@[expose] def rescale (u : IntegralDual U) (v : IntegralDual V) (w : Fin 6 → F) :
    Fin 6 → F :=
  six (scale u 1 * w 0) (scale u 2 * w 1) (scale u 3 * w 2)
    (scale u 4 * w 3) (scale v 1 * w 4) (scale v 2 * w 5)

theorem leading_equation (u : IntegralDual U) (v : IntegralDual V) (Q : Quad)
    (hu : U.card = 6) (hv : V.card = 3) (w : Fin 6 → F) (s : Side) :
    (∑ i, atInt (0 : F) ((ordered u v Q).body s i) * w i) =
      Q.site s * form (rescale u v w) s (Q.site s) := by
  let z := Q.site s
  rw [six_sum]
  change atInt (0 : F) (row u 1 z) * w 0 + (atInt (0 : F) (row u 2 z) * w 1 +
    (atInt (0 : F) (row u 3 z) * w 2 + (atInt (0 : F) (row u 4 z) * w 3 +
    (atInt (0 : F) (C (sign s) * row v 1 z) * w 4 +
      atInt (0 : F) (C (sign s) * row v 2 z) * w 5)))) =
    z * (scale u 1 * w 0 + scale u 2 * w 1 * z + scale u 3 * w 2 * z ^ 2 +
      scale u 4 * w 3 * z ^ 3 + (sign s : F) * (scale v 1 * w 4 + scale v 2 * w 5 * z))
  simp only [map_mul, atInt_C]
  rw [head_at u (by omega : 1 < U.card), head_at u (by omega : 2 < U.card),
    head_at u (by omega : 3 < U.card), head_at u (by omega : 4 < U.card),
    head_at v (by omega : 1 < V.card), head_at v (by omega : 2 < V.card)]
  ring

theorem ordered_pivot (u : IntegralDual U) (v : IntegralDual V) (Q : Quad)
    (hu : U.card = 6) (hv : V.card = 3) : (ordered u v Q).solitary sample := by
  intro w he
  have h (i : Fin 6) :
      Q.site (sample i) * form (rescale u v w) (sample i) (Q.site (sample i)) = 0 := by
    rw [← leading_equation u v Q hu hv]
    exact he i
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ := separate Q (rescale u v w) h
  change scale u 1 * w 0 = 0 at h₀
  change scale u 2 * w 1 = 0 at h₁
  change scale u 3 * w 2 = 0 at h₂
  change scale u 4 * w 3 = 0 at h₃
  change scale v 1 * w 4 = 0 at h₄
  change scale v 2 * w 5 = 0 at h₅
  intro i
  have mem : i ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 6)) := by
    rw [show ({0, 1, 2, 3, 4, 5} : Finset (Fin 6)) = Finset.univ by decide]
    exact Finset.mem_univ i
  simp only [Finset.mem_insert, Finset.mem_singleton] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (mul_eq_zero.mp h₀).resolve_left (scale_live u (by decide : 1 < 11))
  · exact (mul_eq_zero.mp h₁).resolve_left (scale_live u (by decide : 2 < 11))
  · exact (mul_eq_zero.mp h₂).resolve_left (scale_live u (by decide : 3 < 11))
  · exact (mul_eq_zero.mp h₃).resolve_left (scale_live u (by decide : 4 < 11))
  · exact (mul_eq_zero.mp h₄).resolve_left (scale_live v (by decide : 1 < 11))
  · exact (mul_eq_zero.mp h₅).resolve_left (scale_live v (by decide : 2 < 11))

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
