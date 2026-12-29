module

public import RFT31LastPaired

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

open CongruenceTorus HalfGuard AnchorSlot

variable {ξ u t ω : ℂ} {a p m k : ℕ} {S : Finset Label} {q : ℤ} {i : Fin 29} {b : Bool}

theorem even_target (hu : IsPrimitiveRoot u 3) (hw : IsPrimitiveRoot ω 26) (ht : t ≠ 0)
    {r : ℕ} (hs : obstruction (individual i b u ω t) S r) :
    ∃ z : ℤ, (∑ k ∈ S, individual i false u ω t k) = ((2*z : ℤ) : ℂ) := by
  have hh := hs.2.2.2.2
  cases b
  · refine ⟨13*r, ?_⟩
    rw [hh, Int.cast_mul, Int.cast_ofNat, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    ring
  · have he := Finset.sum_congr (rfl : S = S) (fun k _ => full_pair hu hw ht i k)
    rw [Finset.sum_add_distrib, hh, ← Finset.mul_sum] at he
    refine ⟨(∑ k ∈ S, pairedHalf k) - 13*r, ?_⟩
    have hm : ((∑ k ∈ S, pairedHalf k : ℤ) : ℂ) = ∑ k ∈ S, (pairedHalf k : ℂ) :=
      map_sum (Int.castRingHom ℂ) _ _
    rw [Int.cast_mul, Int.cast_ofNat, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
      Int.cast_natCast, hm]
    rw [eq_sub_of_add_eq he]
    ring

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry
