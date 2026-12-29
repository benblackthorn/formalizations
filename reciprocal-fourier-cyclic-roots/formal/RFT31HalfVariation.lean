module

public import RFT31HalfDirect

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard

open CongruenceTorus AnchorSlot

variable {u t v ω : ℂ} {m r p : ℕ} {S : Finset Label} {f : ℂ → ℂ}
variable {c : ZMod 5 → ℂ} {i : Fin 29} {b : Bool}

theorem subtotal_band (hu : IsPrimitiveRoot u 3) (p : ℕ) (ω : ℂ) (S : Finset Label) :
    band 5 2 (subtotal S p u ω) := by
  refine total S (fun k y => profile ω (shore p u y) k) ?_
  intro k
  obtain ⟨a, ha⟩ := value_band (by decide : 2*2 < 5) (packed_narrow hu p) ω k
  refine ⟨a, fun y hy => ?_⟩
  dsimp only
  rw [profile, unshift p u hy]
  exact ha y hy

theorem active_centre (hu : IsPrimitiveRoot u 3) (hw : IsPrimitiveRoot ω 26)
    (hS : S.Nonempty) (hU : S ≠ Finset.univ) (r : ℕ)
    (hc : represents (subtotal S (word i b) u ω) c) : c 2 ≠ 26*(r : ℂ) := by
  intro h
  apply constant_exclusion hu hw i b hS hU r
  rw [three_average hc hu, h, mul_comm]

theorem twist_failure (hu : IsPrimitiveRoot u 3) (hw : IsPrimitiveRoot ω 26)
    (ht : t ≠ 0) (hv : IsPrimitiveRoot v m) (hm : 3 ≤ m)
    (i : Fin 29) (b : Bool) (hS : S.Nonempty) (hU : S ≠ Finset.univ) (r : ℕ) :
    ∃ j < m, subtotal S (word i b) u ω (t*v^j) ≠ 26*(r : ℂ) := by
  obtain ⟨a, ha⟩ := subtotal_band hu (word i b) ω S
  have hh : represents (subtotal S (word i b) u ω) a := ha
  by_contra! H
  have hp := average hh ht hv hm
  have he : (∑ j ∈ Finset.range m, subtotal S (word i b) u ω (t*v^j)) =
      ∑ _ ∈ Finset.range m, 26*(r : ℂ) :=
    Finset.sum_congr rfl fun j hj => H j (Finset.mem_range.mp hj)
  rw [he, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hp
  exact active_centre (i := i) (b := b) hu hw hS hU r hh
    (mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega : m ≠ 0)) hp.symm)

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard
