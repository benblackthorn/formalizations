module

public import Cyc22PaleyFourLine
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- The moment test is attached at the four given physical column
sites and three given majority residues. The minority offset may be 0. -/
theorem four_link {q : C22ProjectiveRoot} {C D : Keys} {A B : Signal}
    {t i j w h x u v : F} (g : ChannelsAt q {t,i,j} {w} C D A B)
    (hi : t ≠ i) (hj : t ≠ j) (hij : i ≠ j)
    (hh : h ∈ C) (hx : x ∈ C) (hu : u ∈ D) (hv : v ∈ D)
    (hs : ReverseAxes (x-h) (u-h) (v-h)) (hk : 3 ≤ (C ∪ D).card) :
    h+x = u+v ∧ t+i+j = 3*w ∧ (w=t ∨ i=w ∨ j=w) := by
  have hn : fiveAmp q B h w ≠ 0 := by
    apply g.five_spike
    have he : ({t,i,j} : Keys).card = 3 :=
      Finset.card_eq_three.mpr ⟨t,i,j,hi,hj,hij,rfl⟩
    rw [he]
    exact hk
  have hh₀ : probe q A h t h = -(fiveAmp q B h w) := by
    rw [g.five_plus t h hh,sub_self,mul_zero,capWave_zero,mul_one]
  let L := fourLine q (i-t) (j-t) (fiveAmp q A h i) (fiveAmp q A h j)
  have hp : L (x-h) = -fiveAmp q B h w * (capWave q ((w-t)*(x-h))-1) := by
    unfold L
    rw [four_probe_line (q := q) g.left hi hj hij h x,g.five_plus t x hx,hh₀]
    ring
  have hm (r : F) (hr : r ∈ D) :
      L (r-h) = fiveAmp q B h w * (capWave q ((w-t)*(r-h))+1) := by
    unfold L
    rw [four_probe_line (q := q) g.left hi hj hij h r,g.five_minus t r hr,hh₀]
    ring
  have hz := four_eliminate (q := q) (a := i-t) (b := j-t)
    (α := fiveAmp q A h i) (β := fiveAmp q A h j) hn hp (hm u hu) (hm v hv)
  obtain ⟨hc,ht,hw⟩ := four_force (sub_ne_zero.mpr hi.symm) (sub_ne_zero.mpr hj.symm)
    (fun e => hij (five_shift_cancel t e)) hs hz
  refine ⟨?_,?_,?_⟩
  · linear_combination hc
  · linear_combination ht
  · rcases hw with e|e|e
    · exact .inl (sub_eq_zero.mp e)
    · exact .inr (.inl (five_shift_cancel t e))
    · exact .inr (.inr (five_shift_cancel t e))

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
