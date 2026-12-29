module

public import Cyc22PaleyBandSixDuet

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

/-- Both centre equations vanish separately. At +u and +v the two
equations differ by the minority sign. No denominator is divided out. -/
theorem odd_channels (q : C22ProjectiveRoot) (z k : F)
    {i j : Fin 5} (h : i ≠ j) (l u v : Fin 5) :
    ∃ A B, ChannelsAt q (arms z i j) (fourWings z l)
      (fourTriple k u) (fourTriple k v) A B := by
  let c (s : Fin 5) (r : F) := score q (-1) s r
  let d := c l (fourRay u)
  let e := c l (fourRay v)
  have hd : d ≠ 0 := score_live q l u
  obtain ⟨x,y,hn,he⟩ := two_slots
    (e*c i (fourRay u)+d*c i (fourRay v)) (e*c j (fourRay u)+d*c j (fourRay v))
  let g (r : F) := x * c i r + y * c j r
  have huv : d*g (fourRay v) + g (fourRay u)*e = 0 := by
    dsimp only [g]
    linear_combination he
  let A := duet q z k (-1) i j (d*x) (d*y)
  let B := wing q z k (-1) l (-g (fourRay u))
  have hw (r : F) : ft q A (k+r) = capWave q (r*z) * (d*g r) := by
    dsimp only [A,g,c]
    rw [duet_wave]
    ring
  have ht (r : F) : ft q B (k+r) = capWave q (r*z) * (-g (fourRay u) * c l r) :=
    wing_wave q z k r (-1) l _
  have hv : A ≠ 0 := by
    simpa only [zero_add,A] using duet_ne q z k (-1) i j (d*x) (d*y) h
      (hn.imp (mul_ne_zero hd) (mul_ne_zero hd)) 0 rfl rfl
  have gs (r : F) : g (-r) = -g r := by
    dsimp only [g,c]
    rw [score_odd,score_odd]
    ring
  have gz : g 0 = 0 := by simp only [g,c,centre_odd,mul_zero,add_zero]
  have cs (r : F) : c l (-r) = -c l r := score_odd q r l
  have cz : c l 0 = 0 := centre_odd q l
  refine ⟨A,B,duet_within q z k (-1) i j (d*x) (d*y),
    wing_within q z k (-1) l _,?_,?_,fun he => hv he.1⟩
  · intro r hr
    have hp (a : F) (ha : d*g a + -g (fourRay u) * c l a = 0) :
        ft q (A+B) (k+a) = 0 := by
      rw [ft_add,Pi.add_apply,hw,ht,← mul_add,ha,mul_zero]
    simp only [fourTriple,fourWings,Finset.mem_insert,Finset.mem_singleton,
      sub_eq_add_neg] at hr
    rcases hr with rfl|rfl|rfl
    · simpa only [add_zero] using hp 0 (by rw [gz,cz]; ring)
    · exact hp (fourRay u) (by dsimp only [d]; ring)
    · exact hp (-fourRay u) (by rw [gs,cs]; dsimp only [d]; ring)
  · intro r hr
    have hm (a : F) (ha : d*g a - -g (fourRay u) * c l a = 0) :
        ft q (A-B) (k+a) = 0 := by
      rw [ft_sub,Pi.sub_apply,hw,ht,← mul_sub,ha,mul_zero]
    simp only [fourTriple,fourWings,Finset.mem_insert,Finset.mem_singleton,
      sub_eq_add_neg] at hr
    rcases hr with rfl|rfl|rfl
    · simpa only [add_zero] using hm 0 (by rw [gz,cz]; ring)
    · exact hm (fourRay v) (by dsimp only [e] at huv; linear_combination huv)
    · exact hm (-fourRay v) (by rw [gs,cs]; dsimp only [e] at huv; linear_combination -huv)

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
