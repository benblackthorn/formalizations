module

public import Cyc22DigitsLabelCentralFlatQuadPrint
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

theorem pocket_inj (i : Fin 4) : Function.Injective (fun k => positions (pocket i k)) := by
  let f := fun k => positions (pocket i k)
  have hh : (Finset.univ.image f).card = (Finset.univ : Finset (Fin (nCard i))).card := by
    unfold f
    fin_cases i <;> decide
  exact fun _ _ he => (Finset.card_image_iff.mp hh) (Finset.mem_univ _)
    (Finset.mem_univ _) he

theorem strict_four {Y T : Keys} (hy : Y.card = 4) (ht : T.card = 4) :
    Y.card < (Tᶜ).card := by
  rw [hy,Finset.card_compl,ZMod.card,ht]; decide

theorem label_read {i j : Fin 4} {p : Form i} {s : Form j} (hp : p ∈ forms i)
    (hs : s ∈ forms j) (he : stamp i p = stamp j s) :
    i = j ∧ p.2 = s.2 ∧ positions (pocket i p.1) = positions (pocket j s.1) := by
  obtain ⟨k,⟨r,a⟩,b,c,h,d⟩ := p
  obtain ⟨k',⟨r',a'⟩,b',c',h',d'⟩ := s
  have ha : a ∈ slopes (shapeIndex i) := form_mem.mp hp
  have ha' : a' ∈ slopes (shapeIndex j) := form_mem.mp hs
  have hy := four_sites (shift_clean r (slope_unit ha) (cloud_clean i))
  have hy' := four_sites (shift_clean r' (slope_unit ha') (cloud_clean j))
  have ht := four_sites (shift_clean r (slope_unit ha) (tickets i k).1)
  have ht' := four_sites (shift_clean r' (slope_unit ha') (tickets j k').1)
  have hv : (c,h,d) = (c',h',d') := physical_inj (congrArg Prod.snd he)
  obtain ⟨hb,hT,hY⟩ := place_unique (d := b) (e := b')
    (strict_four hy ht) (strict_four hy' ht') (congrArg Prod.fst he)
  rw [shift_sites,shift_sites,cloud_tag,cloud_tag] at hY
  obtain ⟨hr,hi,hu⟩ := recover_plain ha ha' hY
  have hij : i = j := Fin.ext (congrArg (Fin.val : Fin 9 → ℕ) hi)
  subst r' a'
  have hK := congrArg (fun T : Keys => Tᶜ) hT
  simp only [compl_compl,shift_sites,changeKeys] at hK
  exact ⟨hij,Prod.ext rfl (Prod.ext hb hv),Finset.image_injective (change_inj r (slope_unit ha)) hK⟩

theorem stamp_inj (i : Fin 4) : Set.InjOn (stamp i) ↑(forms i) := by
  intro p hp s hs he
  obtain ⟨_,hh,hk⟩ := label_read hp hs he
  exact Prod.ext (pocket_inj i hk) hh

theorem prints_apart :
    Set.PairwiseDisjoint ↑(Finset.univ : Finset (Fin 4)) prints := by
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro p hp hs
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨b,hb,he⟩ := Finset.mem_image.mp hs
  exact hij (label_read ha hb he.symm).1

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
