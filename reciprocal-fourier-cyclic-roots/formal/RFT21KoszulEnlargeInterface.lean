module

public import Mathlib.RingTheory.Ideal.Defs
import Mathlib.Tactic.Ring

public section
noncomputable section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Koszul

variable {R : Type*} [CommRing R]

/-- Ideal obtained by adjoining one element. -/
@[expose] def enlarge (J : Ideal R) (g : R) : Ideal R where
  carrier := {x | ∃ t : R, x - g*t ∈ J}
  zero_mem' := by
    refine ⟨0,?_⟩
    rw [mul_zero,sub_zero]
    exact J.zero_mem
  add_mem' := by
    intro x y hx hy
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    refine ⟨u+v,?_⟩
    rw [show x+y-g*(u+v) = (x-g*u)+(y-g*v) by ring]
    exact J.add_mem hu hv
  smul_mem' := by
    intro c x hx
    obtain ⟨u,hu⟩ := hx
    refine ⟨c*u,?_⟩
    change c*x-g*(c*u) ∈ J
    rw [mul_left_comm g c u,← mul_sub]
    exact J.smul_mem c hu

theorem enlarge_iff (J : Ideal R) (g x : R) :
    x ∈ enlarge J g ↔ ∃ t : R, x - g*t ∈ J := Iff.rfl

/-- Once the x-row is imposed, the old xy-row is redundant as an
ideal generator. No regularity, field or reducedness is assumed. -/
theorem enlarge_mul_absorb (I : Ideal R) (x y : R) :
    enlarge (enlarge I (x*y)) x = enlarge I x := by
  ext z
  constructor
  · intro hz
    obtain ⟨a, ha⟩ := (enlarge_iff (enlarge I (x*y)) x z).mp hz
    obtain ⟨b, hb⟩ := (enlarge_iff I (x*y) (z-x*a)).mp ha
    apply (enlarge_iff I x z).mpr
    refine ⟨a+y*b, ?_⟩
    rw [show z-x*(a+y*b) = (z-x*a)-(x*y)*b by ring]
    exact hb
  · intro hz
    obtain ⟨a, ha⟩ := (enlarge_iff I x z).mp hz
    apply (enlarge_iff (enlarge I (x*y)) x z).mpr
    refine ⟨a, (enlarge_iff I (x*y) (z-x*a)).mpr ⟨0, ?_⟩⟩
    simpa only [mul_zero, sub_zero] using ha

end Koszul
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
