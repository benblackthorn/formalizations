module

public import Cyc22DigitsLabelCentralFlatJetDuoDecode
import Mathlib.Data.Finset.Card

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

open C22Digits.Center (sides cover)

variable {q : C22ProjectiveRoot} {U V : Shore} {i : Fin 8}

theorem duo_shape (hi : i = 3 ∨ i = 4) (hs : sector (U,V) = i) :
    bandMinority U = 3 ∧ 2 ≤ doubles V := by
  have ex₀ : i ≠ 0 := by rcases hi with rfl|rfl <;> decide
  have ex₁ : i ≠ 1 := by rcases hi with rfl|rfl <;> decide
  have ex₂ : i ≠ 2 := by rcases hi with rfl|rfl <;> decide
  have ex₅ : i ≠ 5 := by rcases hi with rfl|rfl <;> decide
  have ex₆ : i ≠ 6 := by rcases hi with rfl|rfl <;> decide
  have ex₇ : i ≠ 7 := by rcases hi with rfl|rfl <;> decide
  simp only [sector] at hs
  split at hs
  · split at hs
    · exact False.elim (ex₀ hs.symm)
    exact False.elim (ex₁ hs.symm)
  split at hs
  · split at hs
    · exact False.elim (ex₂ hs.symm)
    exact ⟨by assumption,by omega⟩
  split at hs
  · exact False.elim (ex₅ hs.symm)
  split at hs
  · exact False.elim (ex₆ hs.symm)
  exact False.elim (ex₇ hs.symm)

theorem duo_labels (hi : i = 3 ∨ i = 4) (hm : (U,V) ∈ sectorMasks q i) :
    ∃ (b c : Bool) (y t : Labels) (u v h k : F) (N : Keys) (A B : Signal),
      Clean y ∧ Clean t ∧ Duo u v h k N ∧
      pairedRow b (Sites t) (Sites y) = U ∧ duoColumn c u v h k N = V ∧
      DuoAt q y t u v h k N A B := by
  obtain ⟨⟨hu,hv,_,ho,he,hr,hg⟩,hs⟩ := sector_mem.mp hm
  obtain ⟨hb,hd⟩ := duo_shape hi hs
  obtain ⟨X,Y,hX,hx,hy⟩ := sides U
  obtain ⟨C,D,hC,_,hd'⟩ := sides V
  obtain ⟨h₂,h₃⟩ := cover hv hC
  obtain ⟨b,hu'⟩ := place_exact hX
  obtain ⟨c,hv'⟩ := place_exact hC
  have ha := (split_numbers U).1
  obtain ⟨y,hy',ey⟩ := pack_three (hy.trans hb)
  have hp : (Xᶜ).card = 3 := by rw [Finset.card_compl,ZMod.card]; omega
  obtain ⟨t,ht',et⟩ := pack_three hp
  have ex : (Sites t)ᶜ = X := by rw [et,compl_compl]
  have hh : ((C ∪ D)ᶜ).card = 2 := by rw [Finset.card_compl,ZMod.card]; omega
  obtain ⟨u,v,h,k,m,ec,ed⟩ := duo_from_sizes (by omega : (C ∩ D).card = 2)
    hh (by omega) (by omega)
  obtain ⟨A,B,w⟩ := recover_channels (q := q) hX hC (by omega)
  refine ⟨b,c,y,t,u,v,h,k,D \ C,A,B,hy',ht',m,?_,?_,?_⟩
  · rw [pairedRow,ex,ey,hu']
  · rw [duoColumn,← ec,← ed,hv']
  rw [DuoAt,ex,ey,← ec,← ed]
  exact w

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
