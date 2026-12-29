module

public import Cyc22DigitsLabelCentralFlatQuadAlternate

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {h r v a : F} {d : Bool} {T Y D : Keys}
  {y t : Quartet} {z : Four ℂ} {A B : Signal}

theorem centre_nonlive (b c : Bool) (h : F) (hy : Separated y) (ht : Separated t)
    (hc : CentreZero q d y t) : (lineBin q (grid b c h d y t)).2 ≠ 0 := by
  classical
  obtain ⟨z,hz,h₀⟩ := hc
  have hl : live (train4 q h y z) ⊆ Finset.univ.erase h := by
    intro r hr
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
    rintro rfl
    exact (live_mem.mp hr) ((train_center4 _ _ _ _).trans h₀)
  have hn := Finset.card_le_card hl
  rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,ZMod.card] at hn
  rw [grid,(four_read b c h (four_sites ht) hy hz).2.2,channelBin]
  change 11 - ((live (ft q (plain4A q h d y z + plain4B q h y z))).card +
    (live (ft q (plain4A q h d y z - plain4B q h y z))).card) ≠ 0
  rw [plain4A,plain4B,synth_count q (palette_sound h d)]
  omega

theorem split_joint {p : Masks} (hp : p ∈ sectorMasks q 5) : ¬ Joint q p := by
  obtain ⟨U,V⟩ := p
  obtain ⟨b,c,h,d,y,t,hy,ht,rfl,rfl,_⟩ := five_actual.mp hp
  intro hj
  rcases (actual_split q b c h d hy ht).mp hp with he|he
  · exact centre_nonlive b c h hy ht he (congrArg Prod.snd hj.1.2.2)
  have hf : lineBin q (other (grid b c h d y t)) = (0,0) := hj.2.2.2
  rw [paired_grid] at hf
  exact centre_nonlive (!b) (!c) h ht hy he (congrArg Prod.snd hf)

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
