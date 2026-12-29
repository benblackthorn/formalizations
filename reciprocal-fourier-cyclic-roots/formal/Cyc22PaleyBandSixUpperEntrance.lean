module

public import Cyc22PaleyBandSixGateEntrance
public import Cyc22CapPhysical
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Upper

variable {q : C22ProjectiveRoot} {U V : Shore}

/-- Only the larger row channel is moved first. Positive and
negative columns are still in the original physical order. -/
theorem orient (h : (U,V) ∈ live q) :
    ∃ M L : Keys, ∃ b : Bool, ∃ A B : Signal,
      U = facing M L b ∧ M.card = majority U ∧ M.card + L.card = 6 ∧
        ChannelsAt q M L (keys V 0) (keys V 1) A B := by
  obtain ⟨hu,_,_,hr⟩ := live_iff.mp h
  obtain ⟨A,B,g⟩ := physical_channels (q := q) (U := U) (V := V) (by omega)
  have hm := key_majority U
  have ht := key_total U
  by_cases he : (keys U 0).card = majority U
  · exact ⟨keys U 0,keys U 1,false,A,B,
      by change U = pack (keys U 0) (keys U 1); rw [pack_keys],he,ht.trans hu,g⟩
  · exact ⟨keys U 1,keys U 0,true,B,A,
      by change U = pack (keys U 0) (keys U 1); rw [pack_keys],by omega,by omega,g.swap⟩

theorem orient_four (h : (U,V) ∈ live q) (m : majority U = 4) :
    ∃ M L : Keys, ∃ b : Bool, ∃ A B : Signal, U = facing M L b ∧
      M.card = 4 ∧ L.card = 2 ∧ V ∈ Cubic.columns ∧
      ChannelsAt q M L (keys V 0) (keys V 1) A B := by
  obtain ⟨M,L,b,A,B,e,hm,ht,g⟩ := orient h
  exact ⟨M,L,b,A,B,e,hm.trans m,by omega,Gate.physical_column h m,g⟩

theorem orient_five (h : (U,V) ∈ live q) (m : majority U = 5) :
    ∃ M L P N : Keys, ∃ b c : Bool, ∃ A B : Signal,
      U = facing M L b ∧ V = facing P N c ∧ M.card = 5 ∧ L.card = 1 ∧
      P.card = majority V ∧ 3 ≤ P.card ∧ 2 ≤ N.card ∧ P.card + N.card = 6 ∧
      Disjoint P N ∧ (P.card = 3 → c = false) ∧ ChannelsAt q M L P N A B := by
  obtain ⟨M,L,b,A,B,e,hm,ht,g⟩ := orient h
  obtain ⟨hu,hv,hb,_⟩ := live_iff.mp h
  have hd : doubles V = 0 ∧ 3 ≤ majority V ∧ majority V ≤ 4 := by
    rcases (visit_shape hu hv hb).2 with ⟨_,a,d⟩|⟨_,a,d⟩|⟨a,_,_⟩ <;> omega
  have hp := key_majority V
  have hn := key_total V
  have h₀ : Disjoint (keys V 0) (keys V 1) := by
    rw [Finset.disjoint_iff_inter_eq_empty,← Finset.card_eq_zero,key_inter]
    exact hd.1
  by_cases hc : (keys V 0).card = majority V
  · exact ⟨M,L,keys V 0,keys V 1,b,false,A,B,e,
      by change V = pack (keys V 0) (keys V 1); rw [pack_keys],
      hm.trans m,by omega,hc,by omega,by omega,by omega,h₀,fun _ => rfl,g⟩
  · exact ⟨M,L,keys V 1,keys V 0,b,true,A,-B,e,
      by change V = pack (keys V 0) (keys V 1); rw [pack_keys],
      hm.trans m,by omega,by omega,by omega,by omega,by omega,h₀.symm,
      fun h' => False.elim (by omega),g.exchange⟩

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
