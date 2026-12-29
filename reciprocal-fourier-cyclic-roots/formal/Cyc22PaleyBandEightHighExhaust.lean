module

public import Cyc22PaleyBandEightHighUnique

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenSix

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField

open BandSeven.Parity

theorem twice_same {x y : F} (h : dyad x = dyad y) : dyad (2*x) = dyad (2*y) := by
  have hx : x ∈ dyad y := by rw [← h]; simp [dyad]
  simp only [dyad,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with he|he
  · rw [he]
  · rw [he,mul_neg,dyad_neg]

theorem cover_centered {K H : Keys} {d : F} {q : C22ProjectiveRoot}
    (ha : Admitted K H (dyad d)) (hd : d ≠ 0)
    (hv : Circuit q K H (dyad d)) :
    ∃ a : Form, omittedRow a = K ∧ holesAt a = H ∧ pairAt a = dyad d := by
  obtain ⟨i,hk,_⟩ := index_of_four ha.four
  subst K
  obtain ⟨hi,h,hh,ht,hg⟩ := (criterion ha hd).mp hv
  obtain ⟨j,hj⟩ := dyad_rep hh
  have h₀ : triple (fourRay j) = H := by rw [ht,triple_insert,triple_insert,hj]
  rcases code_cases hi ha.nz with ⟨b,n,he⟩|⟨n,he⟩
  · subst i
    obtain ⟨k,hk⟩ := dyad_rep hd
    have hne : k ≠ j := by
      intro he
      have hh' := ha.apart
      rw [ht] at hh'
      apply (distinct_iff hd).mp hh'
      rw [hk,hj,he]
    let s : Cross := ⟨j,k,Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩⟩
    exact ⟨.inl ((b,n),s),rfl,h₀,hk.symm⟩
  · subst i
    have h₂ := hg.resolve_left (oblique_not_mirror n)
    exact ⟨.inr (n,j),rfl,h₀,(h₂.trans (twice_same hj)).symm⟩

theorem physical_onto {q : C22ProjectiveRoot} {T : Masks} (hp : T ∈ sector q) :
    ∃ p : Parameters, physical p = T := by
  obtain ⟨y,b,c,K,H,N,he,ha,hv⟩ := original.mp hp
  obtain ⟨z,d,hd,hn⟩ := midpoint ha.two
  subst N
  let G := move (-z) H
  have hg : H = move z G := (moved_back z H).symm
  have h' : Admitted K G (dyad d) := by
    refine ⟨ha.four,ha.nz,by rw [show G = move (-z) H from rfl,move_card,ha.three],
      dyad_card hd,?_⟩
    have hs := move_apart (z := -z) ha.apart
    rw [undo_move] at hs
    exact hs
  have hv' : Circuit q K G (dyad d) := by
    apply move_strip (z := z)
    rw [← hg]
    exact hv
  obtain ⟨a,h₁,h₂,h₃⟩ := cover_centered h' hd hv'
  refine ⟨((y,z),(b,c),a),?_⟩
  change labels y b c (omittedRow a) (move z (holesAt a)) (move z (pairAt a)) = T
  rw [h₁,h₂,h₃,← hg,he]

end SevenSix

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
