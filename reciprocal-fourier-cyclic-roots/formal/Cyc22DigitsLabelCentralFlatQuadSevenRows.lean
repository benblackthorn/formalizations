module

public import Cyc22DigitsLabelCentralFlatQuadSevenSlope

import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Low

variable {Y T D J E : Keys} {q : C22ProjectiveRoot} {A B : Signal}

/-- The only overlap obstruction still needed: a minority signal
on three keys meets the four omitted positions but leaves at least
two of them unused. The two doubles and two holes are literal. -/
abbrev Scarce (q : C22ProjectiveRoot) : Prop :=
  ∀ {T E D J : Keys}, T.card = 4 → E.card = 3 → D.card = 5 → J.card = 5 →
    (J \ D).card = 2 → ¬Disjoint E T → 2 ≤ (T \ E).card →
    ∀ {A B : Signal}, ¬ChannelsAt q Tᶜ E Dᶜ J A B

theorem disjoint_stop (ht : T.card = 4) (he : E.card = 3) (hd : Disjoint E T)
    (hs : total T = 5*total E) (hc : shift E T = 0) : False := by
  have hs' : total (E ∪ T) = total E + total T := Finset.sum_union hd
  have he' : second (E ∪ T) = second E + second T := Finset.sum_union hd
  have hf : (E ∪ T)ᶜ.card = 4 := by
    rw [Finset.card_compl,ZMod.card,Finset.card_union_of_disjoint hd,he,ht]
  apply spread_nonzero hf
  calc
    _ = -shift E T - 110 * (total E)^2 := by
      unfold shift spread
      rw [total_compl,second_compl,hs',he',hs]
      ring
    _ = 0 := by rw [hc,show (110:F)=0 by decide]; ring

theorem subset_stop (ht : T.card = 4) (he : E.card = 3) (hsu : E ⊆ T)
    (hs : total T = 5*total E) (hc : shift E T = 0) : False := by
  have hm : (T \ E).card = 1 := by rw [Finset.card_sdiff_of_subset hsu,ht,he]
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < (T \ E).card)
  obtain ⟨hxT,hxE⟩ := Finset.mem_sdiff.mp hx
  have hu : insert x E = T :=
    Finset.eq_of_subset_of_card_le (Finset.insert_subset hxT hsu)
      (by rw [Finset.card_insert_of_notMem hxE,he,ht])
  have hn : 6*total T-8*total E = 0 := by
    rw [hs]
    calc
      _ = 22*total E := by ring
      _ = 0 := by rw [show (22:F)=0 by decide,zero_mul]
  have h := linear_shift hxE T
  rw [hu,hc,hn,mul_zero,add_zero] at h
  apply mul_ne_zero (by decide : (2:F) ≠ 0) (spread_nonzero ht)
  calc
    _ = shift T T := by unfold shift; ring
    _ = 0 := h

theorem three_stop (jet : Jets q) (rare : Scarce q) (f : Frame Y T D J)
    (he : E.card = 3) (w : ChannelsAt q Tᶜ E Dᶜ J A B) : False := by
  have hc : Eᶜ.card = 8 := by rw [Finset.card_compl,ZMod.card,he]
  obtain ⟨x,y,hx,hy,hxy⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < Eᶜ.card)
  have law (z : F) (hz : z ∉ E) :
      Frame (insert z E) T D J ∧ Singular q (insert z E) T D J := by
    refine ⟨⟨?_,f.t,f.d,f.j,f.lo,f.hi⟩,A,B,w.left,?_,w.plus,w.minus,w.nontrivial⟩
    · rw [Finset.card_insert_of_notMem hz,he]
    exact fun i hi => Finset.mem_insert_of_mem (w.right i hi)
  obtain ⟨fx,wx⟩ := law x (Finset.mem_compl.mp hx)
  obtain ⟨fy,wy⟩ := law y (Finset.mem_compl.mp hy)
  obtain ⟨hz,hs,heq⟩ := two_rows (Finset.mem_compl.mp hx) (Finset.mem_compl.mp hy)
    hxy (branch jet fx wx) (branch jet fy wy)
  have hn := (key_sizes f).1.resolve_left (fun h => two_first jet.leading fx wx h hz)
  have hj : (J \ D).card = 2 := by
    have hk := Finset.card_sdiff_add_card_inter J D
    rw [Finset.inter_comm] at hk
    have hj' := f.j
    unfold nodes at hn
    omega
  by_cases hd : Disjoint E T
  · exact disjoint_stop f.t he hd hs heq
  by_cases sub : E ⊆ T
  · exact subset_stop f.t he sub hs heq
  have hgap : 2 ≤ (T \ E).card := by
    have h1 := Finset.card_sdiff_add_card_inter T E
    have h2 := Finset.card_sdiff_add_card_inter E T
    rw [Finset.inter_comm] at h2
    have h3 : 0 < (E \ T).card := by
      apply Finset.card_pos.mpr
      exact Finset.sdiff_nonempty.mpr sub
    have ht := f.t
    omega
  exact rare f.t he f.d f.j hj hd hgap w

theorem rows_of_scarce (jet : Jets q) (rare : Scarce q) : Rows q := by
  intro Y T D J f A B w
  refine ⟨majority_read jet f w,?_⟩
  ext y
  rw [live_mem]
  refine ⟨w.right y,fun hy hz => ?_⟩
  apply three_stop (E:=Y.erase y) (A:=A) (B:=B) jet rare f
  · rw [Finset.card_erase_of_mem hy,f.y]
  refine ⟨w.left,?_,w.plus,w.minus,w.nontrivial⟩
  intro x hx
  exact Finset.mem_erase.mpr ⟨fun e => hx (e.symm ▸ hz),w.right x hx⟩

theorem visibility_of_scarce (jet : Jets q) (rare : Scarce q) : Visibility q :=
  on_rows jet (rows_of_scarce jet rare)

end Low

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
