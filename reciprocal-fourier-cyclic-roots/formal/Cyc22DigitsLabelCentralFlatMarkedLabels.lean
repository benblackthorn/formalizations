module

public import Cyc22DigitsLabelCentralFlatMarkedRank
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open C22Digits.Center (sides cover)
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {U V : Shore}

private theorem marked_shape (hs : sector (U,V) = 1) :
    bandMinority U = 2 ∧ doubles V ≠ 0 := by
  by_cases h₂ : bandMinority U = 2
  · refine ⟨h₂,?_⟩
    intro h
    simp only [sector,ite_eq_left h₂,ite_eq_left h] at hs
    exact (by decide : (0 : Fin 8) ≠ 1) hs
  exfalso
  simp only [sector,ite_eq_right h₂] at hs
  split at hs
  · split at hs
    · exact (by decide : (2 : Fin 8) ≠ 1) hs
    · split at hs
      · exact (by decide : (3 : Fin 8) ≠ 1) hs
      · exact (by decide : (4 : Fin 8) ≠ 1) hs
  · split at hs
    · exact (by decide : (5 : Fin 8) ≠ 1) hs
    · split at hs
      · exact (by decide : (6 : Fin 8) ≠ 1) hs
      · exact (by decide : (7 : Fin 8) ≠ 1) hs

/-- No normalization, orientation choice or free set of signs.
Every accepted physical mask recovers literal u, v and N. -/
theorem marked_labels (hm : (U,V) ∈ sectorMasks q 1) :
    ∃ b c u v N s t y z, InBand u v N ∧ s ≠ t ∧ y ≠ z ∧
      pairedRow b {s,t} {y,z} = U ∧ markedColumn c u v N = V ∧
      request q N u v y z s = request q N u v y z t := by
  obtain ⟨⟨hu,hv,_,hb,he,hr,_⟩,hs⟩ := sector_mem.mp hm
  obtain ⟨h₂,h₀⟩ := marked_shape hs
  obtain ⟨X,Y,hX,hx,hy⟩ := sides U
  obtain ⟨C,D,hC,hc,hd⟩ := sides V
  obtain ⟨hi,hw⟩ := cover hv hC
  have h₁ := (split_numbers U).1
  have hl : ((C ∪ D)ᶜ).card = 1 := by rw [Finset.card_compl,ZMod.card]; omega
  obtain ⟨u,hi'⟩ := Finset.card_eq_one.mp (show (C ∩ D).card = 1 by omega)
  obtain ⟨v,hl'⟩ := Finset.card_eq_one.mp hl
  obtain ⟨m,h₃,h₄⟩ := mark_recover hi' hl'
  let N := D \ C
  have h₅ : D.card = N.card+1 := by
    exact (congrArg Finset.card h₄).trans (Finset.card_insert_of_notMem m.un)
  have hn : InBand u v N := ⟨m,by omega,by omega⟩
  obtain ⟨b,hu'⟩ := place_exact hX
  obtain ⟨c,hv'⟩ := place_exact hC
  have ht : (Xᶜ).card = 2 := by rw [Finset.card_compl,ZMod.card]; omega
  obtain ⟨s,t,hst,hT⟩ := Finset.card_eq_two.mp ht
  obtain ⟨y,z,hyz,hY⟩ := Finset.card_eq_two.mp (show Y.card = 2 by omega)
  have hrow : pairedRow b {s,t} {y,z} = U := by
    rw [pairedRow,← hT,← hY,compl_compl,hu']
  have hcol : markedColumn c u v N = V := by
    change place c (bright v (D \ C)) (dark u (D \ C)) = V
    exact (congrArg₂ (place c) h₃.symm h₄.symm).trans hv'
  rw [← hrow,← hcol] at hm
  exact ⟨b,c,u,v,N,s,t,y,z,hn,hst,hyz,hrow,hcol,(marked_iff q b c hn hst hyz).mp hm⟩

theorem marked_inj {b c : Bool} {u v u' v' : F} {N K : Keys}
    (m : InBand u v N) (n : InBand u' v' K)
    (he : markedColumn b u v N = markedColumn c u' v' K) :
    b = c ∧ u = u' ∧ v = v' ∧ N = K := by
  obtain ⟨hb,hc,hd⟩ := place_unique (d := b) (e := c) (marked_sizes m).2.2
    (marked_sizes n).2.2 he
  have h₁ : ({u} : Keys) = {u'} := by
    rw [← mark_inter m.toMarks,hc,hd,mark_inter n.toMarks]
  have h₂ : ({v} : Keys) = {v'} := by
    rw [← mark_hole m.toMarks,hc,hd,mark_hole n.toMarks]
  have h₃ : N = K := by
    calc
      _ = dark u N \ bright v N := (mark_neg m.toMarks).symm
      _ = dark u' K \ bright v' K := by rw [hc,hd]
      _ = _ := mark_neg n.toMarks
  exact ⟨hb,by simpa using h₁,by simpa using h₂,h₃⟩

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
