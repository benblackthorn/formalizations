module

public import Cyc22DigitsLabelCentralFlatQuadColour

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

open C22Digits.Center (Sides sides cover)

variable {U V : Shore} {q : C22ProjectiveRoot}

/-- On the strict front, sector 5 is exactly the signed
7+4 by 6+5 transversal shape at rank ten. -/
theorem five_gate :
    (U,V) ∈ sectorMasks q 5 ↔
      U.card = 11 ∧ V.card = 11 ∧ bandMinority U = 4 ∧ bandMinority V = 5 ∧
      doubles V = 0 ∧ (c22OrderedFourierMinor q U V).rank = 10 := by
  rw [sector_mem]
  constructor
  · rintro ⟨⟨hu,hv,hb,ho,hd,_,hr⟩,hs⟩
    have h₂ : bandMinority U ≠ 2 := by
      intro h
      simp only [sector,ite_eq_left h] at hs
      split at hs
      · exact (by decide : (0 : Fin 8) ≠ 5) hs
      exact (by decide : (1 : Fin 8) ≠ 5) hs
    have h₃ : bandMinority U ≠ 3 := by
      intro h
      simp only [sector,ite_eq_right h₂,ite_eq_left h] at hs
      split at hs
      · exact (by decide : (2 : Fin 8) ≠ 5) hs
      split at hs
      · exact (by decide : (3 : Fin 8) ≠ 5) hs
      exact (by decide : (4 : Fin 8) ≠ 5) hs
    refine ⟨hu,hv,by omega,by omega,?_,hr⟩
    by_contra hn
    simp only [sector,ite_eq_right h₂,ite_eq_right h₃,ite_eq_right hn] at hs
    split at hs
    · exact (by decide : (6 : Fin 8) ≠ 5) hs
    exact (by decide : (7 : Fin 8) ≠ 5) hs
  rintro ⟨hu,hv,hb,he,hv₀,hr⟩
  refine ⟨⟨hu,hv,by omega,by omega,by omega,by omega,hr⟩,?_⟩
  simp only [sector,hb,he,hv₀]; decide

theorem five_palette (hm : (U,V) ∈ sectorMasks q 5) :
    ∃ X Y C D a, Sides U X Y ∧ Sides V C D ∧ X.card = 7 ∧ Y.card = 4 ∧
      C.card = 6 ∧ Transversal C D (centreKey D) a := by
  obtain ⟨hu,hv,hb,he,hv₀,hr⟩ := five_gate.mp hm
  obtain ⟨X,Y,hX,hx,hy⟩ := sides U
  obtain ⟨C,D,hC,hc,hd⟩ := sides V
  obtain ⟨hi,hs⟩ := cover hv hC
  have ha := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (hi.trans hv₀))
  have hf : C ∪ D = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,ZMod.card]
    omega
  have hr' := (split_numbers U).1
  have hc' := (split_numbers V).1
  rw [sectorMasks,Finset.mem_filter,front_mem,line_mem,mem_squareMasks] at hm
  have ht := signed_tail hu hv hC hm.1.1.1.2 (show (c22OrderedFourierMinor q U V).rank <
    U.card by omega)
  rw [show majority U = 7 by omega,hb] at ht
  have hq := nodal_scatter (C := C) (D := D) (by omega) (by omega) ha hf ht
  obtain ⟨a,h⟩ := paley_of_scatter ha hf (by omega) (by omega) hq
  exact ⟨X,Y,C,D,a,hX,hC,by omega,by omega,by omega,h⟩

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
