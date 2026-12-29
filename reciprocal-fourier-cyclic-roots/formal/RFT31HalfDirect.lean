module

public import RFT31HalfAverage
public import RFT31HalfBatch

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard

open CongruenceTorus AnchorSlot

variable {u t v ω : ℂ} {m r p : ℕ} {S : Finset Label} {f : ℂ → ℂ}
variable {c : ZMod 5 → ℂ} {i : Fin 29} {b : Bool}

theorem neutral (hu : IsPrimitiveRoot u 3) (i : Fin 29) (b : Bool) :
    batch (word i b) u (fun j => u^j) 3 13 = -3 := by
  have hr : represents (fun y => lag (member i b u y) 13) (slots (word i b) u) :=
    fun _ ht => half_series hu ht _
  have ha := three_average hr hu
  rw [(table_entries i b hu).1, mul_neg_one] at ha
  exact ha

theorem constant_exclusion (hu : IsPrimitiveRoot u 3) (hw : IsPrimitiveRoot ω 26)
    (i : Fin 29) (b : Bool) (hS : S.Nonempty) (hU : S ≠ Finset.univ) (r : ℕ) :
    (∑ j ∈ Finset.range 3, subtotal S (word i b) u ω (u^j)) ≠ 26*(r : ℂ)*3 := by
  intro he
  let v : ℕ → ℂ := fun j => u^j
  have hv (j : ℕ) : v j ^ 30 = 1 := by
    rw [show v j = u^j from rfl, pow_flip, enlarged hu.pow_eq_one
      (by decide : 3 ∣ 30), one_pow]
  have hh : obs ω S (batch (word i b) u v 3) = 26*(r : ℂ)*((3 : ℕ) : ℂ) := by
    rw [obs_batch, Nat.cast_ofNat]
    exact he
  have hx := pinned_batch hu hw (fun j => ShortRelation.nonzero (by decide) (hv j)) i b 3
  have hz := trace_sum hw hx (orbit hu hw hv hh)
  unfold v at hz
  rw [neutral hu, Nat.cast_ofNat, neg_add_cancel, mul_zero] at hz
  exact mul_ne_zero (deficit_ne hS hU r) (by norm_num : (3 : ℂ) ≠ 0) hz

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard
