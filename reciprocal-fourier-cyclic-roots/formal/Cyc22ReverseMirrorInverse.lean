module

public import Cyc22ReverseMirrorLabels

/-! Recover the labels of each shore in both directions. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

theorem read_row {s t : Fin 2} {a b : F} {H : Keys} {U : Shore}
    (hr : s ≠ t) (hb : b ≠ 0) (hh : pulled a b H = tips)
    (z : Layout (pulled a b (keys U s)) (pulled a b (keys U t))) :
    readRow U = (s,H) := by
  have hs := z.large
  have ht := z.small
  rw [pulled_card a _ hb] at hs ht
  have hl := pull_injective a hb ((holes z).trans hh.symm)
  rcases parity_pair hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp [readRow,hs,hl]
  rw [Finset.union_comm] at hl
  simp [readRow,ht,hl]

theorem read_col {u v : Fin 2} {V : Shore} (hc : u ≠ v)
    (hC : (keys V u).card = 8) (hD : (keys V v).card = 2) :
    readCol V = (u,keys V v) := by
  rcases parity_pair hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp [readCol,hC]
  simp [readCol,hD]

theorem write_row {s t : Fin 2} {a b : F} {H : Keys} {U : Shore}
    (hr : s ≠ t) (hb : b ≠ 0) (hh : pulled a b H = tips)
    (z : Layout (pulled a b (keys U s)) (pulled a b (keys U t)))
    (hy : pulled a b (keys U t) = rowFour) : buildRow (s,H) = U := by
  change taggedShore s (H ∪ stencil H rowFour)ᶜ (stencil H rowFour) = U
  refine tag_build hr ?_ ?_
  · apply pull_injective a hb
    rw [pull_compl,pull_union,hh,pull_stencil hb hh four_reflect,bigger z,hy]
  apply pull_injective a hb
  rw [pull_stencil hb hh four_reflect,hy]

theorem write_col {u v : Fin 2} {m n : F} {V : Shore}
    (hc : u ≠ v) (hn : n ≠ 0) (hd : pulled m n (keys V v) = tips)
    (he : (pulled m n (keys V u))ᶜ = visible) : buildCol (u,keys V v) = V := by
  change taggedShore u (stencil (keys V v) visible)ᶜ (keys V v) = V
  refine tag_build hc ?_ ?_
  · apply pull_injective m hn
    rw [pull_compl,pull_stencil hn hd three_reflect,← he,compl_compl]
  rfl

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror
