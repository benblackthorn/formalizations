module

public import Cyc22DigitsLabelCentralFlatQuadPinPrint
import Mathlib.Data.Finset.Card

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

theorem pinLabel_read {i j : Fin 4} {p : PinForm i} {s : PinForm j} (hp : p ∈ pinForms i)
    (hs : s ∈ pinForms j) (he : sealD i p = sealD j s) :
    i = j ∧ p.2 = s.2 ∧ positions (pocket i p.1) = positions (pocket j s.1) := by
  obtain ⟨k,⟨r,a⟩,b,c,h,d⟩ := p
  obtain ⟨k',⟨r',a'⟩,b',c',h',d'⟩ := s
  have ha : a ∈ slopes (shapeIndex i) := (pinForm_mem.mp hp).1
  have ha' : a' ∈ slopes (shapeIndex j) := (pinForm_mem.mp hs).1
  have hy := four_sites (shift_clean r (slope_unit ha) (cloud_clean i))
  have hy' := four_sites (shift_clean r' (slope_unit ha') (cloud_clean j))
  have ht := four_sites (shift_clean r (slope_unit ha) (tickets i k).1)
  have ht' := four_sites (shift_clean r' (slope_unit ha') (tickets j k').1)
  have hn : h ≠ d := (pinForm_mem.mp hp).2
  have hn' : h' ≠ d' := (pinForm_mem.mp hs).2
  have hc : pinC c h d = pinC c' h' d' := congrArg Prod.snd he
  obtain ⟨hc',hh,hd,_⟩ := marked_inj (cut_band hn) (cut_band hn') hc
  have hv : (c,h,d) = (c',h',d') := Prod.ext hc' (Prod.ext hh hd)
  obtain ⟨hb,hT,hY⟩ := place_unique (d := b) (e := b')
    (strict_four hy ht) (strict_four hy' ht') (congrArg Prod.fst he)
  rw [shift_sites,shift_sites,cloud_tag,cloud_tag] at hY
  obtain ⟨hr,hi,hu⟩ := recover_plain ha ha' hY
  have hij : i = j := Fin.ext (congrArg (Fin.val : Fin 9 → ℕ) hi)
  subst r' a'
  have hK := congrArg (fun T : Keys => Tᶜ) hT
  simp only [compl_compl,shift_sites,changeKeys] at hK
  exact ⟨hij,Prod.ext rfl (Prod.ext hb hv),Finset.image_injective (change_inj r (slope_unit ha)) hK⟩

theorem sealD_inj (i : Fin 4) : Set.InjOn (sealD i) ↑(pinForms i) := by
  intro p hp s hs he
  obtain ⟨_,hh,hk⟩ := pinLabel_read hp hs he
  exact Prod.ext (pocket_inj i hk) hh

theorem pinPrints_apart :
    Set.PairwiseDisjoint ↑(Finset.univ : Finset (Fin 4)) pinPrints := by
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro p hp hs
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨b,hb,he⟩ := Finset.mem_image.mp hs
  exact hij (pinLabel_read ha hb he.symm).1

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
