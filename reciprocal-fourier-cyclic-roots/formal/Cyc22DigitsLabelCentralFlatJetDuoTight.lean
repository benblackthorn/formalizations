module

public import Cyc22DigitsLabelCentralFlatJetDuoSwapRow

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

variable {u v h k : F} {N : Keys} {q : C22ProjectiveRoot}
  {y t : Labels} {A B : Signal}

/-- If one required majority coefficient were zero, keep
the entire minority word and insert any absent minority key.
Both physical layers would then have the column sizes. -/
theorem four_major (b c : Bool) (hy : Clean y) (ht : Clean t) (m : Duo u v h k N)
    (hc : N.card = 2) (w : DuoAt q y t u v h k N A B) :
    live A = (Sites t)ᶜ := by
  ext x
  rw [live_mem]
  refine ⟨w.left x,?_⟩
  intro hx hz
  have he : (Sites y).card < (Finset.univ : Keys).card := by
    rw [three_keys hy,Finset.card_univ,ZMod.card]; decide
  obtain ⟨z,_,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card he
  obtain ⟨r,_,hr⟩ := exchange_row b c w hz z
  have ha : (((Sites t)ᶜ).erase x).card = 7 := by
    rw [Finset.card_erase_of_mem hx,majority_eight ht]
  have hb : (insert z (Sites y)).card = 4 := by
    rw [Finset.card_insert_of_notMem hn,three_keys hy]
  obtain ⟨hp,hm⟩ := m.sizes
  exact equal_sides_forbidden (X := ((Sites t)ᶜ).erase x) (Y := insert z (Sites y)) b c
    (by omega : (lowSide u v N).card ≤ (highSide h k N).card) (by omega) (by omega) hr

theorem four_original (b c : Bool) (hy : Clean y) (ht : Clean t)
    (m : Duo u v h k N) (hc : N.card = 2) (w : DuoAt q y t u v h k N A B) :
    lineBin q (pairedRow b (Sites t) (Sites y),duoColumn c u v h k N) = (0,0) := by
  rw [(duo_line b c hy ht m w).2,four_major b c hy ht m hc w,majority_eight ht]

theorem three_support {U V : Shore} (hm : (U,V) ∈ sectorMasks q 3) :
    lineBin q (U,V) = (0,0) := by
  obtain ⟨b,c,y,t,u,v,h,k,N,A,B,hy,ht,m,rfl,rfl,w⟩ := duo_labels (.inl rfl) hm
  have hs := (sector_mem.mp hm).2
  have hb := (three_data b (three_keys ht) (three_keys hy)).2
  obtain ⟨_,he,hr⟩ := m.data c
  simp only [sector,hb,hr,he,ite_eq_right (by decide : (3 : ℕ) ≠ 2),ite_true,
    ite_eq_right (by decide : ¬ (2 : ℕ) < 2)] at hs
  refine four_original b c hy ht m ?_ w
  split at hs
  · omega
  exact False.elim ((by decide : (4 : Fin 8) ≠ 3) hs)

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
