module

import Cyc22PaleySixFieldCommon
public import Cyc22PaleySevenFourCut
import Mathlib.Data.Finset.Image

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenField.FourRow

open SixField

/-- Affine image of the four offsets zero, one, four and five. -/
abbrev strip (k l : F) : Keys :=
  {k+(↑(0:ℕ):F)*l,k+(↑(1:ℕ):F)*l,k+(↑(4:ℕ):F)*l,k+(↑(5:ℕ):F)*l}

/-- Affine image of the three offsets two, three and eight. -/
abbrev gaps (k l : F) : Keys :=
  {k+(↑(2:ℕ):F)*l,k+(↑(3:ℕ):F)*l,k+(↑(8:ℕ):F)*l}

/-- A single affine reindexing handles both parity layers. -/
theorem rebase (k l : F) :
    outer k l = strip (k-5*l) (2*l) ∧ SixField.inner k l = gaps (k-5*l) (2*l) := by
  have ht (S : Keys) : arcs k l (S.image (fun x => -5+x*2)) = arcs (k-5*l) (2*l) S := by
    rw [arcs,arcs,Finset.image_image]
    congr 1
    funext x
    change k+(-5+x*2)*l = k-5*l+x*(2*l)
    ring
  constructor
  · rw [outer,show ({3,-3,5,-5} : Keys) =
        ({0,1,4,5} : Keys).image (fun x => -5+x*2) by decide,ht]
    simp [strip,arcs]
  · rw [SixField.inner,show ({0,1,-1} : Keys) =
        ({2,3,8} : Keys).image (fun x => -5+x*2) by decide,ht]
    simp [gaps,arcs]

/-- Septet of transformed amplitudes at the selected affine sites. -/
@[expose] def amps (q : C22ProjectiveRoot) (A B : Signal) (k l h : F) : Septet :=
  ⟨fiveAmp q A h (k+0*l),fiveAmp q A h (k+1*l),fiveAmp q B h (k+2*l),
    fiveAmp q B h (k+3*l),fiveAmp q A h (k+4*l),fiveAmp q A h (k+5*l),
    fiveAmp q B h (k+8*l)⟩

theorem amps_live {q : C22ProjectiveRoot} {A B : Signal} {k l : F} {C D : Keys}
    (g : ChannelsAt q (strip k l) (gaps k l) C D A B) (h : F) :
    (amps q A B k l h).live := by
  rintro ⟨ha,hb,hc,hd,he,hf,hw⟩
  apply g.nontrivial
  constructor
  · funext i
    change A i = 0
    by_contra hn
    have hm := g.left i hn
    simp only [strip,Finset.mem_insert,Finset.mem_singleton] at hm
    have hi : fiveAmp q A h i ≠ 0 := mul_ne_zero hn (capWave_ne q _)
    rcases hm with rfl|rfl|rfl|rfl
    · exact hi ha
    · exact hi hb
    · exact hi he
    · exact hi hf
  · funext i
    change B i = 0
    by_contra hn
    have hm := g.right i hn
    simp only [gaps,Finset.mem_insert,Finset.mem_singleton] at hm
    have hi : fiveAmp q B h i ≠ 0 := mul_ne_zero hn (capWave_ne q _)
    rcases hm with rfl|rfl|rfl
    · exact hi hc
    · exact hi hd
    · exact hi hw

end SevenField.FourRow

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
