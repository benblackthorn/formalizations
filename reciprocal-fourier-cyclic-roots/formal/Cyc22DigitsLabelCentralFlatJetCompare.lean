module

public import Cyc22DigitsLabelCentralFlatJetSlope

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {N : Keys} {m : Six} {y t : Labels}

theorem straight_clean {s : F} (h : s ≠ 0) : Clean (straight s) := by
  have he : straight s = changeThree 0 s (straight 1) := by
    funext i
    fin_cases i <;> simp [changeThree,changeKey,straight]
  rw [he]
  exact move_clean 0 h (by decide)

theorem straight_stats (s : F) :
    mean (straight s) = 0 ∧ sqr (straight s) = 2*s^2 ∧ cub (straight s) = 0 := by
  have hm : mean (straight s) = 0 := by simp [mean,total,straight]
  refine ⟨hm,?_,?_⟩ <;> simp only [sqr,cub,pw,centred,hm,sub_zero] <;>
    simp [straight] <;> ring

theorem same_cubic_zero (hy : Clean y) (ht : Clean t)
    (hq : sqr t = m.ratio*sqr y) (hh : m.ratio^5 = 1) : cub y = 0 ↔ cub t = 0 := by
  rw [(shape hy).2.1,(shape ht).2.1,hq,mul_pow,hh,one_mul]

theorem nonprogression_gate (hy : Clean y) (ht : Clean t)
    (hq : sqr t = m.ratio*sqr y) (hu : m.uL*cub y = m.uR*cub t)
    (hh : m.ratio^5 = 1) (hc : cub y ≠ 0) : m.uL^2 = m.ratio^3*m.uR^2 := by
  have hk : cub t ≠ 0 := mt (same_cubic_zero hy ht hq hh).mpr hc
  have he := congrArg (fun z : F => z^2) hu
  change (m.uL*cub y)^2 = (m.uR*cub t)^2 at he
  rw [mul_pow m.uL,mul_pow m.uR,(shape hy).2.2 hc,(shape ht).2.2 hk,hq,
    mul_pow m.ratio] at he
  apply mul_right_cancel₀ (pow_ne_zero 3 (shape hy).1)
  rw [he,← mul_assoc,mul_comm (m.uR^2)]

theorem straight_forbidden (q : C22ProjectiveRoot) (ht : Clean t)
    (hm : mean t = 0) (hp : RimRecord N m.ratio)
    (hh : m.ratio^5 = 1) (hq : sqr t = m.ratio*sqr (straight 1))
    (he : signedBorder N (straight 1) t 0 1 = 0) : False := by
  have hy := straight_clean (by decide : (1 : F) ≠ 0)
  have hu := (same_cubic_zero hy ht hq hh).mp (straight_stats 1).2.2
  obtain ⟨i,rfl,hi⟩ := hp
  obtain ⟨h₀,h₂,h₃⟩ := straight_stats (rims i).2
  have hs : sqr (straight (rims i).2) = sqr t := by
    rw [h₂,hq,(straight_stats 1).2.1,hi,one_pow,mul_one,mul_comm]
  have hx := recover_sites (h₀.trans hm.symm) hs (h₃.trans hu.symm)
  exact rim_blocked q i (rename_zero hy (straight_clean (rim_unit i)) rfl hx he)

theorem skew_forbidden (q : C22ProjectiveRoot) (hm : mean t = 0)
    (hp : BendPass N m) (hq : sqr t = m.ratio*sqr skewBase)
    (hu : m.uL*cub skewBase = m.uR*cub t)
    (he : signedBorder N skewBase t 0 1 = 0) : False := by
  obtain ⟨hρ,heq,hn,i,rfl⟩ := hp
  rw [hρ,one_mul] at hq
  rw [heq] at hu
  have hs : mean skewBase = 0 := by decide
  have hy : Clean skewBase := by decide
  have ht := recover_sites (hs.trans hm.symm) hq.symm (mul_left_cancel₀ hn hu)
  exact bend_blocked q i (rename_zero hy hy rfl ht he)

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
