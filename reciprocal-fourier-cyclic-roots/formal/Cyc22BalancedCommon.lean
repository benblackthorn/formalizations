module

public import Cyc22BalancedChart

/-!
# The common residue is not an excuse to discard the long channel
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {U V : Shore}

theorem Chart.both (h : Chart q U V) : h.y ∈ keys U 0 ∧ h.y ∈ keys U 1 := by
  rw [← Finset.mem_inter, h.common]
  exact Finset.mem_singleton_self _

/-- If the long signal vanishes identically, both parts are supported
in the one common residue. The nonempty short equations kill the difference. -/
theorem Chart.live (h : Chart q U V) : h.A+h.B ≠ 0 := by
  intro hz
  have hs : Within {h.y} (h.A-h.B) := by
    intro x hx
    have hr := congrFun hz x
    change h.A x + h.B x = 0 at hr
    change h.A x - h.B x ≠ 0 at hx
    have ha : h.A x ≠ 0 := by
      intro e
      rw [e, zero_add] at hr
      exact hx (by rw [e,hr,sub_self])
    have hb : h.B x ≠ 0 := by
      intro e
      rw [e, add_zero] at hr
      exact hx (by rw [e,hr,sub_self])
    rw [← h.common, Finset.mem_inter]
    exact ⟨h.left x ha, h.right x hb⟩
  have hsub := prime_cut hs h.minus (by rw [h.small, Finset.card_singleton]; decide)
  have he := sub_eq_zero.mp hsub
  have hb : h.B = 0 := by
    funext x
    have hv := congrFun hz x
    change h.A x + h.B x = 0 at hv
    rw [he, ← two_mul] at hv
    exact (mul_eq_zero.mp hv).resolve_left (by norm_num)
  exact h.active ⟨he.trans hb,hb⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end
