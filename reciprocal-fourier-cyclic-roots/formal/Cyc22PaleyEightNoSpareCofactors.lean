module

import Cyc22PaleyEightNoSpareCommon
public import Cyc22PaleyEightNoSpareReverse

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

namespace FiveCut

variable {q : C22ProjectiveRoot} {X Y C D : Keys} {A B : Signal}
  {t : Quartet} {m : CentralFold.TripleJets.Labels} {d : F}

/-- Four-entry row obtained by appending a site to three labels. -/
abbrev border (m : CentralFold.TripleJets.Labels) (x : F) : Row F := ![m 0,m 1,m 2,x]

/-- Vanishing sum of modulated four-by-four determinants. -/
abbrev matrixZero (q : C22ProjectiveRoot) (Y : Keys) (m : CentralFold.TripleJets.Labels)
    (t : Quartet) (d : F) :=
  (∑ x ∈ Y, capWave q (d*x) * (patch q (border m x) (-slots t)).det) = 0

theorem border_zero (w : ChannelsAt q X Y C D A B)
    (e : Disjoint X Y) (c : C.card = 7) (h : positions t = Cᶜ)
    (l : Sites m = (X ∪ Y)ᶜ) (k : d ∈ C ∩ D) :
    matrixZero q Y m t d := by
  obtain ⟨r,_,u,a⟩ := plus_row w e
  have b : Within Cᶜ (ft q (A+B)) :=
    fun x z => Finset.mem_compl.mpr fun y => z (w.plus x y)
  have f : (Cᶜ).card = 4 := by rw [Finset.card_compl,ZMod.card,c]
  have i : Indexed (slots t) Cᶜ := by rw [← h]; exact slots_cover _
  have z (j : Fin 3) :
      read (projected q (A+B) t) (inverseWave q t (m j)) = 0 := by
    have v := in_sites m j
    rw [l] at v
    have p : (A+B) (m j) = 0 :=
      Classical.byContradiction fun g => Finset.mem_compl.mp v (r _ g)
    rw [reverse_read i f b,p,mul_zero]
  have s : read (projected q (A+B) t) (mixed q t Y d) = 0 := by
    rw [mixed_read i f b w.right u,shared_zero w k,mul_zero]
  have j := kernel_zero (projected_live i f b a) (z 0) (z 1) (z 2) s
  rw [mixed,blade_sum] at j
  simp only [blade_smul,inverseWave] at j
  simpa only [matrixZero,border,patch_back] using j

end FiveCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
