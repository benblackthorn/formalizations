module

public import Cyc22DigitsLabelCentralFlatJetPhysical
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open C22Digits.Center (sides cover)
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {U V : Shore}

theorem sector_two_keys (hs : sector (U,V) = 2) :
    bandMinority U = 3 ∧ doubles V < 2 := by
  simp only [sector] at hs
  split at hs
  · split at hs
    · exact False.elim ((by decide : (0 : Fin 8) ≠ 2) hs)
    · exact False.elim ((by decide : (1 : Fin 8) ≠ 2) hs)
  · split at hs
    · split at hs
      · exact ⟨by assumption,by assumption⟩
      · split at hs
        · exact False.elim ((by decide : (3 : Fin 8) ≠ 2) hs)
        · exact False.elim ((by decide : (4 : Fin 8) ≠ 2) hs)
    · split at hs
      · exact False.elim ((by decide : (5 : Fin 8) ≠ 2) hs)
      · split at hs
        · exact False.elim ((by decide : (6 : Fin 8) ≠ 2) hs)
        · exact False.elim ((by decide : (7 : Fin 8) ≠ 2) hs)

private theorem full_partition {C D : Keys} (hi : (C ∩ D).card = 0)
    (hw : (C ∪ D).card = 11) : Dᶜ = C := by
  have hu : C ∪ D = (Finset.univ : Keys) :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_univ,ZMod.card,hw])
  have hd := Finset.disjoint_left.mp
    (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hi))
  ext i
  rw [Finset.mem_compl]
  exact ⟨fun hn => (Finset.mem_union.mp (show i ∈ C ∪ D by
    rw [hu]; exact Finset.mem_univ i)).resolve_right hn,fun hc => hd hc⟩

/-- Recover actual ordered labels in the two channel cases.
There is no condition that the two row triples be disjoint. -/
theorem sector_two_data (hm : (U,V) ∈ sectorMasks q 2) :
    ∃ b c y t, Clean y ∧ Clean t ∧ pairedRow b (Sites t) (Sites y) = U ∧
      ((∃ (N : Keys) (A B : Signal), 4 ≤ N.card ∧ N.card ≤ 5 ∧ place c Nᶜ N = V ∧
        ChannelsAt q (Sites t)ᶜ (Sites y) Nᶜ N A B) ∨
       (∃ (u v : F) (N : Keys) (A B : Signal), InBand u v N ∧ 3 ≤ N.card ∧
        markedColumn c u v N = V ∧
        ChannelsAt q (Sites t)ᶜ (Sites y) (bright v N) (dark u N) A B)) := by
  obtain ⟨⟨hu,hv,_,ho,he,_,hk⟩,hs⟩ := sector_mem.mp hm
  obtain ⟨hb,hr⟩ := sector_two_keys hs
  obtain ⟨X,Y,hX,hx,hy⟩ := sides U
  obtain ⟨C,D,hC,_,hd⟩ := sides V
  obtain ⟨hi,hw⟩ := cover hv hC
  obtain ⟨b,hu'⟩ := place_exact hX
  obtain ⟨c,hv'⟩ := place_exact hC
  have h₁ := (split_numbers U).1
  obtain ⟨y,hy',hy₀⟩ := pack_three (hy.trans hb)
  have hp : (Xᶜ).card = 3 := by rw [Finset.card_compl,ZMod.card]; omega
  obtain ⟨t,ht,ht₀⟩ := pack_three hp
  have hx₀ : (Sites t)ᶜ = X := by rw [ht₀,compl_compl]
  refine ⟨b,c,y,t,hy',ht,by rw [pairedRow,hx₀,hy₀,hu'],?_⟩
  obtain ⟨A,B,w⟩ := recover_channels (q := q) hX hC (by omega)
  rw [hx₀,hy₀]
  rcases (show doubles V = 0 ∨ doubles V = 1 by omega) with h|h
  · have h₀ := full_partition (hi.trans h) (by omega)
    exact .inl ⟨D,A,B,by omega,by omega,by rw [h₀,hv'],by rw [h₀]; exact w⟩
  · have hl : ((C ∪ D)ᶜ).card = 1 := by rw [Finset.card_compl,ZMod.card]; omega
    obtain ⟨u,hu₀⟩ := Finset.card_eq_one.mp (hi.trans h)
    obtain ⟨v,hv₀⟩ := Finset.card_eq_one.mp hl
    obtain ⟨m,h₃,h₄⟩ := mark_recover hu₀ hv₀
    have hn : D.card = (D \ C).card + 1 :=
      (congrArg Finset.card h₄).trans (Finset.card_insert_of_notMem m.un)
    exact .inr ⟨u,v,D \ C,A,B,⟨m,by omega,by omega⟩,by omega,
      by rw [markedColumn,← h₃,← h₄,hv'],by rw [← h₃,← h₄]; exact w⟩

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
