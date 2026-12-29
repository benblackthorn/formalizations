module

import RFT31SlotQuartic
public import RFT31HalfVariation

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard

open CongruenceTorus AnchorSlot

variable {u t v ω : ℂ} {m r p : ℕ} {S : Finset Label} {f : ℂ → ℂ}
variable {c : ZMod 5 → ℂ} {i : Fin 29} {b : Bool}

theorem at_most_four (hu : IsPrimitiveRoot u 3) (hw : IsPrimitiveRoot ω 26)
    (ht : t ≠ 0) (hv : IsPrimitiveRoot v m) (hm : 0 < m)
    (i : Fin 29) (b : Bool) (hS : S.Nonempty) (hU : S ≠ Finset.univ) (r : ℕ)
    (J : Finset ℕ) (hj : ∀ j ∈ J, j < m)
    (he : ∀ j ∈ J, subtotal S (word i b) u ω (t*v^j) = 26*(r : ℂ)) :
    J.card ≤ 4 := by
  classical
  obtain ⟨a, _, ha⟩ := twist_failure hu hw (t := 1) one_ne_zero hu le_rfl i b hS hU r
  have hh := hu.ne_zero (by decide)
  obtain ⟨P, hp, hd, hv'⟩ := quartic (subtotal_band hu (word i b) ω S)
    (mul_ne_zero one_ne_zero (pow_ne_zero a hh)) ha
  let g (j : ℕ) := t*v^j
  have hu' : Set.InjOn g J := by
    intro j ha k hb he
    exact hv.pow_inj (hj j ha) (hj k hb) (mul_left_cancel₀ ht he)
  have hz : (J.image g).val ⊆ P.roots := by
    intro y hy
    change y ∈ J.image g at hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    apply (Polynomial.mem_roots hp).mpr
    change P.eval (t*v^j) = 0
    rw [hv' _ (mul_ne_zero ht (pow_ne_zero j (hv.ne_zero hm.ne'))),
      he j hj, sub_self, mul_zero]
  rw [← Finset.card_image_of_injOn hu']
  exact (Polynomial.card_le_degree_of_subset_roots hz).trans hd

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard
