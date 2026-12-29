module

public import Cyc22DigitsLabelCentralFlatMean
public import Cyc22DigitsLabelCentralFlatSectors
public import Cyc22DigitsLabelCentralPaint

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open C22Digits.Center (Paint no_sixth Sides sides cover)
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {C D : Keys} {U V : Shore} {q : C22ProjectiveRoot}

/-- This code uses the true minority colour and its own mean.
The scale is only a witness; multiplying it by a square must
not be counted as a new sign layer. -/
structure Transversal (C D : Keys) (h a : F) : Prop where
  disjoint : Disjoint C D
  full : C ∪ D = Finset.univ
  five : D.card = 5
  mean : centreKey D = h
  paint : Paint C D h a
  central : h ∈ C
  negative : ∀ x, x ∈ D ↔ (x-h)^5 = a^5

theorem paley_of_scatter (ha : Disjoint C D) (hf : C ∪ D = Finset.univ)
    (hl : 3 ≤ D.card) (hu : D.card ≤ 5) (hs : Scatter D) :
    ∃ a, Transversal C D (centreKey D) a := by
  obtain ⟨hc,r,hr⟩ := scatter_colour hl hu hs
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (show 1 < D.card by omega)
  have hex : ∃ z ∈ D, z ≠ centreKey D := by
    by_cases he : x = centreKey D
    · exact ⟨y,hy,fun h => hxy (he.trans h.symm)⟩
    · exact ⟨x,hx,he⟩
  obtain ⟨z,hz,hn⟩ := hex
  let a := z - centreKey D
  have h₀ : a ≠ 0 := sub_ne_zero.mpr hn
  have hk (w : F) (hw : w ∈ D) : (w-centreKey D)^5 = a^5 :=
    (hr w hw).trans (hr z hz).symm
  have hne : centreKey D ∉ D := by
    intro hm
    have he := hk _ hm
    rw [sub_self,zero_pow (by decide : 5 ≠ 0)] at he
    exact pow_ne_zero 5 h₀ he.symm
  have hm : centreKey D ∈ C ∪ D := hf.symm ▸ Finset.mem_univ _
  refine ⟨a,ha,hf,hc,rfl,⟨h₀,fun _ _ he => no_sixth hc hk he,fun w hw _ => hk w hw⟩,
    (Finset.mem_union.mp hm).resolve_right hne,fun w => ⟨hk w,?_⟩⟩
  intro h
  by_contra hw
  exact no_sixth hc hk hw h

theorem zero_shape (hs : sector (U,V) = 0) :
    bandMinority U = 2 ∧ doubles V = 0 := by
  by_cases h₂ : bandMinority U = 2
  · refine ⟨h₂,?_⟩
    by_contra hn
    simp only [sector,ite_eq_left h₂,ite_eq_right hn] at hs
    exact (by decide : (1 : Fin 8) ≠ 0) hs
  exfalso
  simp only [sector,ite_eq_right h₂] at hs
  split at hs
  · split at hs
    · exact (by decide : (2 : Fin 8) ≠ 0) hs
    · split at hs
      · exact (by decide : (3 : Fin 8) ≠ 0) hs
      · exact (by decide : (4 : Fin 8) ≠ 0) hs
  · split at hs
    · exact (by decide : (5 : Fin 8) ≠ 0) hs
    · split at hs
      · exact (by decide : (6 : Fin 8) ≠ 0) hs
      · exact (by decide : (7 : Fin 8) ≠ 0) hs

theorem zero_needs_palette (hm : (U,V) ∈ sectorMasks q 0) :
    ∃ X Y C D a, Sides U X Y ∧ Sides V C D ∧
      X.card = 9 ∧ Y.card = 2 ∧ C.card = 6 ∧ Transversal C D (centreKey D) a := by
  obtain ⟨⟨hu,hv,_,hb,he,_,hk⟩,hs⟩ := sector_mem.mp hm
  obtain ⟨h₂,h₀⟩ := zero_shape hs
  rw [sectorMasks,Finset.mem_filter,front_mem,line_mem,mem_squareMasks] at hm
  obtain ⟨X,Y,hX,hx,hy⟩ := sides U
  obtain ⟨C,D,hC,hc,hd⟩ := sides V
  obtain ⟨hi,hs⟩ := cover hv hC
  have ha := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (hi.trans h₀))
  have hf : C ∪ D = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,ZMod.card]
    omega
  have hr : (c22OrderedFourierMinor q U V).rank < U.card := by omega
  have h := physical_scatter hu hv hC hm.1.1.1.2 hr h₂ h₀
  obtain ⟨a,ht⟩ := paley_of_scatter ha hf (by omega) (by omega) h
  have h₁ := (split_numbers U).1
  have h₃ := (split_numbers V).1
  have h₅ := ht.five
  exact ⟨X,Y,C,D,a,hX,hC,by omega,by omega,by omega,ht⟩

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
