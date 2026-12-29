module

public import Cyc22RestChart

/-! Two signed cubic fibres over the original prime, by explicit polynomial division. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming reverse_three → three_points

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Seed

attribute [local instance] primeFact

theorem linear_coeff {L M x y : F} (h : x ≠ y)
    (h0 : L*x + M = 0) (h1 : L*y + M = 0) : L = 0 ∧ M = 0 := by
  have he : L*(x-y) = 0 := by
    calc
      _ = (L*x+M) - (L*y+M) := by ring
      _ = 0 := by rw [h0, h1, sub_self]
  have hl := (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr h)
  rw [hl, zero_mul, zero_add] at h0
  exact ⟨hl, h0⟩

theorem quad_coeff {L M N x y z : F} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : L*x^2 + M*x + N = 0) (hy : L*y^2 + M*y + N = 0)
    (hz : L*z^2 + M*z + N = 0) : L = 0 ∧ M = 0 := by
  have hs (w : F) (hn : x ≠ w) (hw : L*w^2+M*w+N = 0) : L*(x+w)+M = 0 := by
    refine (mul_eq_zero.mp (show (L*(x+w)+M)*(x-w) = 0 from ?_)).resolve_right
      (sub_ne_zero.mpr hn)
    calc
      _ = (L*x^2+M*x+N) - (L*w^2+M*w+N) := by ring
      _ = 0 := by rw [hx, hw, sub_self]
  exact linear_coeff (fun h => hyz (add_left_cancel h)) (hs y hxy hy) (hs z hxz hz)

/-- Discriminant expression multiplied by the second parameter. -/
@[expose] def away (B C : F) : F := C*(C^2-4*B^3)

/-- Polynomial constraint combining fifth and mixed powers of two parameters. -/
@[expose] def driven (B C : F) : F := -B^5+6*B^2*C^2-1

/-- Mixed tail term of degrees four and five in the parameters. -/
@[expose] def tail (B C : F) : F := B^4*C-3*B*C^3

theorem cubic_mod {B C v : F} (he : v^3 + B*v = C) :
    away B C*v^2 + driven B C*v + tail B C = 0 := by
  have h : v^3 + B*v - C = 0 := sub_eq_zero.mpr he
  calc
    _ = v^11-v - (v^3+B*v-C) *
        (v^8-B*v^6+C*v^5+B^2*v^4-2*B*C*v^3+(C^2-B^3)*v^2+
          3*B^2*C*v+(B^4-3*B*C^2)) := by
        unfold away driven tail
        ring
    _ = 0 := by
      have hv : v^11 = v := ZMod.pow_card v
      rw [h, zero_mul, sub_zero, hv, sub_self]

theorem cubic_trace {B C k : F} {P : Keys} (hp : P.card = 3)
    (h : ∀ x ∈ P, (x-k)^3 + B*(x-k) = C) : away B C = 0 ∧ driven B C = 0 := by
  obtain ⟨x, y, z, hxy, hxz, hyz, he⟩ := three_points hp
  have shift {a b : F} (hh : a ≠ b) : a-k ≠ b-k := by
    intro hs
    exact hh (by calc
      a = a-k+k := by ring
      _ = b := by rw [hs]; ring)
  exact quad_coeff (shift hxy) (shift hxz) (shift hyz)
    (cubic_mod (h x (by rw [he]; simp))) (cubic_mod (h y (by rw [he]; simp)))
    (cubic_mod (h z (by rw [he]; simp)))

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top
