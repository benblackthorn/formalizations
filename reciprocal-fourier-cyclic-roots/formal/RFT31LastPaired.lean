module

public import RFT31LastActual
public import RFT31HalfAnchor

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

open CongruenceTorus HalfGuard AnchorSlot

variable {ξ u t ω : ℂ} {a p m k : ℕ} {S : Finset Label} {q : ℤ} {i : Fin 29} {b : Bool}

/-- Half of the pooled power, one at zero and 27 elsewhere. -/
abbrev pairedHalf (k : Label) : ℤ := if k = 0 then 1 else 27

theorem pair_lag (hu : IsPrimitiveRoot u 3) (hw : IsPrimitiveRoot ω 26) (ht : t ≠ 0)
    (i : Fin 29) (h : Label) :
    lag (member i false u t) h + lag (member i true u t) h =
      (if h = 0 then 54 else 0) - 2 := by
  by_cases he : h = 0
  · subst h
    rw [(signed_pins hu hw ht i false).1, (signed_pins hu hw ht i true).1]
    norm_num
  rw [ite_eq_right he, zero_sub]
  exact (actual_29 i u hu).1 t ht h he

theorem full_pair (hu : IsPrimitiveRoot u 3) (hw : IsPrimitiveRoot ω 26) (ht : t ≠ 0)
    (i : Fin 29) (k : Label) :
    individual i false u ω t k + individual i true u ω t k = 2*(pairedHalf k : ℂ) := by
  have hs : (∑ h, character ω k h) = if k = 0 then (26 : ℂ) else 0 := by
    calc
      _ = ∑ h, character ω h k :=
        Finset.sum_congr rfl (fun h _ => character_flip ω k h)
      _ = _ := by simpa only [Nat.cast_ofNat] using character_total hw k
  have hm : (∑ h, if h = (0 : Label) then character ω k h * 54 else 0) = 54 := by
    simp [character]
  rw [as_lags hw, as_lags hw]
  unfold profile transform
  rw [← Finset.sum_add_distrib]
  simp only [← mul_add, pair_lag hu hw ht, mul_sub, Finset.sum_sub_distrib,
    mul_ite, mul_zero, ← Finset.sum_mul, hs, hm]
  by_cases hk : k = 0 <;> norm_num [pairedHalf, hk, character]

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry
