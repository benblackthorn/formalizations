module

public import Cyc22PaleyBandEightFifthSeats

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming paleySignUnit → token

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFive

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix

/-- Translated mask pair with the prescribed signs and short column choice. -/
@[expose] def offsetMask (p : Offset) : Masks :=
  let y := p.1.1
  let z := p.1.2
  let i := p.2.2.2.1
  let S := p.2.2.2.2.val
  labels y p.2.1.1 p.2.1.2 (removeFifth p.2.2.1.val)
    (move z (vacant (token i) S)) (move z S)

theorem offset_data (q : C22ProjectiveRoot) (p : Offset) :
    ∃ y b c K H N, offsetMask p = labels y b c K H N ∧
      Sides K H N ∧ Circuit q K H N ∧ (∑ k ∈ K, k) ≠ 0 := by
  rcases p with ⟨⟨y,z⟩,⟨b,c⟩,v,i,S⟩
  obtain ⟨s,hg⟩ := (seat_ok S).supply q (unit_key v) z
  exact ⟨y,b,c,removeFifth v.val,move z (vacant (token i) S.val),move z S.val,
    rfl,s,hg,gap_noncentered (unit_key v)⟩

theorem offset_inj (q : C22ProjectiveRoot) : Function.Injective offsetMask := by
  rintro ⟨⟨y,z⟩,⟨b,c⟩,v,i,S⟩ ⟨⟨x,w⟩,⟨d,f⟩,u,j,T⟩ he
  have hs := seat_ok S
  have ht := seat_ok T
  have hu := (hs.supply q (unit_key v) z).1
  have hv := (ht.supply q (unit_key u) w).1
  change labels y b c (removeFifth v.val) (move z (vacant (token i) S.val)) (move z S.val) =
    labels x d f (removeFifth u.val) (move w (vacant (token j) T.val)) (move w T.val) at he
  obtain ⟨hy,hb,hc,hk,hh,hn⟩ := names_inj hu hv he
  have hvu : v = u := Subtype.ext (gap_inj (unit_key v) (unit_key u) hk)
  obtain ⟨hz,hi,hst⟩ := hs.recover_center ht hh hn
  have hij := token_inj hi
  subst j
  have hST : S = T := Subtype.ext hst
  rw [hy,hz,hb,hc,hvu,hST]

theorem offset_of_conditions {q : C22ProjectiveRoot} {K H N : Keys}
    (s : Sides K H N) (g : Circuit q K H N) (hz : (∑ k ∈ K, k) ≠ 0)
    (y : F) (b c : Bool) : ∃ p : Offset, offsetMask p = labels y b c K H N := by
  obtain ⟨hk,z,e,hp⟩ := SevenFive.necessary s g hz
  obtain ⟨i,rfl⟩ := token_ex hp.2.1
  obtain ⟨T,ht,hh,hn⟩ := hp.selection s
  let u : MinusSeat i := ⟨T,Finset.mem_powersetCard.mpr ⟨ht.inner,ht.size⟩⟩
  let v : UnitKey := ⟨_,Finset.mem_erase.mpr ⟨hk.1,Finset.mem_univ _⟩⟩
  refine ⟨((y,z),(b,c),v,⟨i,u⟩),?_⟩
  change labels y b c (removeFifth (-(∑ k ∈ K, k))) (move z (vacant (token i) T))
    (move z T) = _
  rw [← gap_exact hk,← hh,← hn]

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
