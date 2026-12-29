module

public import Cyc22PaleyEightNoSpareRepeatFrobenius

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace Repeated

open FiveCut FourCut

/-- Four distinct retained roots suffice even when one of them is
zero. Every cancellation uses a difference of distinct rows. -/
theorem zero_cubic {T : Keys} {a b : F} (s : T.card = 4)
    (p : ∀ x ∈ T, x*(a*x^2+b) = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨⟨x,m⟩,h,g⟩ := quartet s
  change x ∉ Sites m ∧ Clean m at h
  change insert x (Sites m) = T at g
  have f := p x (by rw [← g]; exact Finset.mem_insert_self _ _)
  have r (i : Fin 3) : a*(x^2+x*m i+(m i)^2)+b = 0 := by
    have k := in_sites m i
    have l : m i ∈ T := by rw [← g]; exact Finset.mem_insert.mpr (Or.inr k)
    exact divided (fun u => h.1 (u.symm ▸ k)) f (p (m i) l)
  have v := difference h.2.1 (r 0) (r 1)
  have w := difference h.2.2.1 (r 0) (r 2)
  have u : a = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h.2.2.2)
    linear_combination v - w
  exact ⟨u,by simpa only [u,zero_mul,zero_add] using r 0⟩

variable {q : C22ProjectiveRoot} {X C D : Keys} {A B : Signal}

theorem Fixed.impossible (f : Fixed q X C D A B) : False := by
  obtain ⟨d,g⟩ := f.quartic
  obtain ⟨l,r⟩ := zero_cubic f.left_four (retained_polynomial g)
  have z : d = 3 := by
    apply mul_left_cancel₀ (by decide : (9:F) ≠ 0)
    linear_combination l + 7*(by decide : (11:F) = 0)
  rw [z] at r
  exact (by decide : (3:F)^2-21*3+1 ≠ 0) r

end Repeated

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
