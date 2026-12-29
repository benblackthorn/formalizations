module

public import RFT31CircleInterpolate
public import RFT31CircleGraph

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle

open CongruenceTorus CongruenceTorus.Indexed Amplitude

variable {n : ℕ} [NeZero n] {s r a q : ℕ} {ω t : ℂ}
variable {v x : ZMod n → ℂ} {V X : Chart n}

/-- The parameter order enters the common reference exponent. The
unknown mate order and its conductor are unrestricted. -/
theorem all_torsion (ha : n + 1 = 3 ^ a) (had : GraphFamily.lengthType n)
    (hω : IsPrimitiveRoot ω n) (hr : 2*r < period s)
    (hv : narrow s r V) (hx : narrow s r X) (hs : tested s V X) : bounded s ω V X := by
  intro q t hq ht
  have hi := torsion_ne (isOfFinOrder_iff_pow_eq_one.mpr ⟨q, hq, ht⟩)
  obtain ⟨hm, av, ax⟩ := all_nonzero ha hω hr hv hx hs t hi
  have hr' : mating (atPhase X t) (atPhase V t) := by
    intro h hh
    rw [add_comm]
    exact hm h hh
  have fv := phase_lcm hv hq ht
  have fx := phase_lcm hx hq ht
  exact ⟨fixed_graphs had hω fv fx hm av ax, fixed_graphs had hω fx fv hr' ax av⟩

theorem six_to_all {V X : Chart 26} (hω : IsPrimitiveRoot ω 26)
    (hv : narrow 0 2 V) (hx : narrow 0 2 X) (hs : tested 0 V X) :
    extendsAt ω V X ∧ bounded 0 ω V X := by
  have ha : 26 + 1 = 3 ^ 3 := by decide
  have had : GraphFamily.lengthType 26 :=
    Or.inr ⟨13, 1, by decide, by decide, by decide, by decide⟩
  have hr : 2*2 < period 0 := by decide
  exact ⟨all_nonzero ha hω hr hv hx hs, all_torsion ha had hω hr hv hx hs⟩

theorem torsion_circle : circle26 := by
  intro V X hv hx hs t ht
  obtain ⟨q, hq, he⟩ := ht.exists_pow_eq_one
  have hω := Complex.isPrimitiveRoot_exp 26 (by decide)
  obtain ⟨fv, fx⟩ := (six_to_all hω hv hx hs).2 q t hq he
  exact ⟨fv.2.2.1, fx.2.2.1⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle
