module

public import RFT31HalfDirect
public import RFT31HalfImpossible

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard

open CongruenceTorus AnchorSlot

variable {u t v ω : ℂ} {m r p : ℕ} {S : Finset Label} {f : ℂ → ℂ}
variable {c : ZMod 5 → ℂ} {i : Fin 29} {b : Bool}

/-- Choice of exponent from one, 157, 313 and 79. -/
abbrev visit (j : ZMod 5) :=
  if j.val = 1 then 1 else if j.val = 2 then 157 else if j.val = 3 then 313 else 79

theorem visit_guard (j : ZMod 5) (hj : j ≠ 0) :
    (visit j).Coprime 390 ∧ visit j % 78 = 1 ∧
      visit j % 30 = (25+6*j.val)%30 := by
  revert hj j
  decide

theorem fifth_values (hu : IsPrimitiveRoot u 3) (hw : IsPrimitiveRoot ω 26)
    (ht : t^30 = 1) (hs : subtotal S p u ω t = 26*(r : ℂ)) (j : ZMod 5) (hj : j ≠ 0) :
    subtotal S p u ω (t^25*(t^6)^j.val) = 26*(r : ℂ) := by
  obtain ⟨ha, hb, hc⟩ := visit_guard j hj
  have hh := powers (by decide : 0 < 390) (by decide) hu hw (enlarged ht (by decide)) ha hb hs
  rw [← periodic ht, hc, periodic ht, pow_add, pow_mul] at hh
  exact hh

theorem small_trace (hu : IsPrimitiveRoot u 3) (hw : IsPrimitiveRoot ω 26)
    (ht : t^30 = 1) (hs : subtotal S (word i b) u ω t = 26*(r : ℂ)) :
    deficit S r = mark S * (lag (member i b u t) 13 + 1) := by
  have h := orbit (p := word i b) (S := S) (r := r) (d := 1)
    (v := fun _ => t) hu hw (fun _ => ht) (by rw [one_batch, Nat.cast_one, mul_one]; exact hs)
  rw [one_batch, Nat.cast_one] at h
  have he := trace_sum hw (signed_pins hu hw (ShortRelation.nonzero (by decide) ht) i b) h
  rwa [mul_one] at he

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard
