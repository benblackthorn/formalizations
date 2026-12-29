module

public import Cyc22ReverseMirrorInverse

/-! Arbitrary unordered pairs give precisely the normalized sets; no injectivity by counting. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

theorem row_build {a b : F} {H : Keys} (hb : b ≠ 0)
    (hh : pulled a b H = tips) {s t : Fin 2} (hr : s ≠ t) :
    Layout (pulled a b (keys (buildRow (s,H)) s))
      (pulled a b (keys (buildRow (s,H)) t)) ∧
    pulled a b (keys (buildRow (s,H)) t) = rowFour ∧ readRow (buildRow (s,H)) = (s,H) := by
  obtain ⟨h,g⟩ := tag_read hr (H ∪ stencil H rowFour)ᶜ (stencil H rowFour)
  have hy : pulled a b (keys (buildRow (s,H)) t) = rowFour := by
    rw [show keys (buildRow (s,H)) t = _ from g,pull_stencil hb hh four_reflect]
  have hz : Layout (pulled a b (keys (buildRow (s,H)) s))
      (pulled a b (keys (buildRow (s,H)) t)) := by
    rw [hy,show keys (buildRow (s,H)) s = _ from h,pull_compl,pull_union,hh,
      pull_stencil hb hh four_reflect]
    exact canonical_layout
  exact ⟨hz,hy,read_row hr hb hh hz⟩

theorem col_build {m n : F} {T : Keys} (hn : n ≠ 0)
    (ht : pulled m n T = tips) {u v : Fin 2} (hc : u ≠ v) :
    (keys (buildCol (u,T)) u).card = 8 ∧
    pulled m n (keys (buildCol (u,T)) v) = tips ∧
    (pulled m n (keys (buildCol (u,T)) u))ᶜ = visible ∧
    readCol (buildCol (u,T)) = (u,T) := by
  obtain ⟨hm,hs⟩ := tag_read hc (stencil T visible)ᶜ T
  have hD : keys (buildCol (u,T)) v = T := hs
  have he : (pulled m n (keys (buildCol (u,T)) u))ᶜ = visible := by
    rw [show keys (buildCol (u,T)) u = _ from hm,pull_compl,
      pull_stencil hn ht three_reflect,compl_compl]
  have hC : (keys (buildCol (u,T)) u).card = 8 := by
    have hj := congrArg Finset.card he
    rw [Finset.card_compl,pulled_card m _ hn,ZMod.card,
      show visible.card = 3 by decide] at hj
    omega
  have hd : pulled m n (keys (buildCol (u,T)) v) = tips := by rw [hD,ht]
  exact ⟨hC,hd,he,(read_col hc hC (pull_size hn hd)).trans (by rw [hD])⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror
