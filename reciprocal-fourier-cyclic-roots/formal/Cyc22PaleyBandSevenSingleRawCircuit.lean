module

public import Cyc22PaleyBandSevenSingleReturn
public import Cyc22PaleyBandSevenSingleCarrier
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

variable {i : Index} {K N : Keys} {q : C22ProjectiveRoot}

theorem raw_circuit (h : Circuit q K (holes i) N) :
    Circuit q (rawK i K) (Parity.code i) (rawN i N) := by
  have hi : 1/stepAt i ≠ 0 := div_ne_zero one_ne_zero (stepAt_ne i)
  have hu (x : F) :
      -i.1/stepAt i + 1/stepAt i*x = undo i x := by
    rw [undo]
    ring
  have hv (S : Keys) :
      (S.image (putBack i)).image (fun x => -i.1/stepAt i + 1/stepAt i*x) = S := by
    rw [Finset.image_image]
    simp only [Function.comp_def,hu,undo_putBack,Finset.image_id']
  have hk : rawK i K = K.image (fun k => 1/stepAt i*k) := by
    unfold rawK
    exact Finset.image_congr fun x _ => by ring
  rw [hk]
  apply normal_circuit (h := -i.1/stepAt i) hi
  rw [index_image,rawN,hv,hv]
  exact h

theorem raw_disjoint (g : Carrier i K N) : Disjoint (Parity.code i) (rawN i N) := by
  refine Finset.disjoint_left.mpr fun x hx hn => ?_
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hn
  exact Finset.disjoint_left.mp g.apart ((restore_holes i t).mpr hx) ht

theorem raw_first (g : Carrier i K N) (y : F) :
    (rawX i y K).card = 6 ∧ y ∈ rawX i y K := by
  have hs : (rawK i K).card = 5 := by rw [← freq_card i,freq_raw,g.five]
  refine ⟨by rw [rawX,key_compl,reflect_card,hs],?_⟩
  apply Finset.mem_compl.mpr
  intro h
  obtain ⟨x,hx,he⟩ := Finset.mem_image.mp h
  have hx₀ : x = 0 := by
    apply neg_eq_zero.mp
    calc
      -x = (y-x)-y := by ring
      _ = 0 := by rw [he,sub_self]
  apply g.nz
  rw [← freq_raw i K]
  exact Finset.mem_image.mpr ⟨x,hx,by rw [hx₀,mul_zero]⟩

theorem raw_second (g : Carrier i K N) :
    (rawM i N).card + (rawN i N).card = 7 ∧
    ((rawN i N).card = 2 ∨ (rawN i N).card = 3) ∧ Disjoint (rawM i N) (rawN i N) := by
  have hs : (rawN i N).card = N.card :=
    Finset.card_image_of_injective N (putBack_inj i)
  have hh : (Parity.code i).card = 4 := by
    rw [index_image,Finset.card_image_of_injective _ (putBack_inj i)]
    exact (panel (frameType i)).card
  refine ⟨?_,by rw [hs]; exact g.small,?_⟩
  · rw [rawM_eq,key_compl,Finset.card_union_of_disjoint (raw_disjoint g),hh]
    have hn := g.small
    omega
  · rw [rawM_eq]
    exact Finset.disjoint_left.mpr fun x hx hn =>
      Finset.mem_compl.mp hx (Finset.mem_union.mpr (.inr hn))

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
