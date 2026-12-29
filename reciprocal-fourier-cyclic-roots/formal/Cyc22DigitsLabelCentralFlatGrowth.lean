module

public import Cyc22SquareCross
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

private theorem keys_grow (U : Shore) (i : Fin 22) (s : Fin 2) :
    keys U s ⊆ keys (insert i U) s :=
  fun _ h => mem_keys.mpr (Finset.mem_insert.mpr (.inr (mem_keys.mp h)))

private theorem grow_card {X Y : Keys} {x : ZMod 11} (hx : x ∈ Y) (h : X ⊆ Y) :
    (insert x X).card ≤ Y.card := by
  apply Finset.card_le_card
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl|hz
  · exact hx
  · exact h hz

private theorem majority_witness (U : Shore) :
    ∃ s : Fin 2, (keys U s).card = majority U := by
  rw [← key_majority]
  rcases le_total (keys U 1).card (keys U 0).card with h|h
  · exact ⟨0,(max_eq_left h).symm⟩
  · exact ⟨1,(max_eq_right h).symm⟩

private theorem missing_key {X : Keys} (h : X.card < 11) :
    ∃ x : ZMod 11, x ∉ X := by
  by_contra hn
  have ht : (Finset.univ : Keys) ⊆ X := by
    intro x _
    by_contra hx
    exact hn ⟨x,hx⟩
  have hu := Finset.card_le_card ht
  rw [Finset.card_univ,ZMod.card] at hu
  omega

theorem increase_majority {U : Shore} (h : majority U < 11) :
    ∃ i ∉ U, majority U < majority (insert i U) := by
  obtain ⟨s,hs⟩ := majority_witness U
  obtain ⟨x,hx⟩ := missing_key (X := keys U s) (by rw [hs]; exact h)
  let i := c22ActualSiteAtCRT s x
  have hnew : x ∈ keys (insert i U) s := mem_keys.mpr (Finset.mem_insert_self i U)
  have hu := grow_card hnew (keys_grow U i s)
  rw [Finset.card_insert_of_notMem hx,hs] at hu
  have hb : (keys (insert i U) s).card ≤ majority (insert i U) := by
    rw [← key_majority]
    rcases parity_cases s with rfl|rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  exact ⟨i,fun hi => hx (mem_keys.mpr hi),hu.trans hb⟩

private theorem missing_mate {U : Shore} (h : U.card = 11) :
    ∃ x : ZMod 11, x ∈ keys U 0 ∪ keys U 1 ∧ x ∉ keys U 0 ∩ keys U 1 := by
  by_contra hn
  have hle : keys U 0 ∪ keys U 1 ⊆ keys U 0 ∩ keys U 1 := by
    intro x hx
    by_contra hh
    exact hn ⟨x,hx,hh⟩
  have hi := Finset.card_le_card hle
  rw [key_inter] at hi
  have ht := key_sizes U
  have hn₀ := Finset.card_le_card
    (show keys U 0 ∩ keys U 1 ⊆ keys U 0 ∪ keys U 1 from
      fun _ hm => Finset.mem_union.mpr (.inl (Finset.mem_inter.mp hm).1))
  rw [key_inter] at hn₀
  omega

/-- Eleven selected sites cannot consist solely of doubletons.
Adjoin the opposite parity at an occupied singleton key. -/
theorem increase_doubles {U : Shore} (h : U.card = 11) :
    ∃ i ∉ U, doubles U < doubles (insert i U) := by
  obtain ⟨x,hx,hn⟩ := missing_mate h
  obtain ⟨i,hi,hboth⟩ : ∃ i ∉ U, x ∈ keys (insert i U) 0 ∩ keys (insert i U) 1 := by
    rcases Finset.mem_union.mp hx with hx₀|hx₁
    · let i := c22ActualSiteAtCRT 1 x
      refine ⟨i,fun hi => hn (Finset.mem_inter.mpr ⟨hx₀,mem_keys.mpr hi⟩),?_⟩
      exact Finset.mem_inter.mpr
        ⟨keys_grow U i 0 hx₀,mem_keys.mpr (Finset.mem_insert_self i U)⟩
    · let i := c22ActualSiteAtCRT 0 x
      refine ⟨i,fun hi => hn (Finset.mem_inter.mpr ⟨mem_keys.mpr hi,hx₁⟩),?_⟩
      exact Finset.mem_inter.mpr
        ⟨mem_keys.mpr (Finset.mem_insert_self i U),keys_grow U i 1 hx₁⟩
  have hsub : keys U 0 ∩ keys U 1 ⊆ keys (insert i U) 0 ∩ keys (insert i U) 1 := by
    intro y hy
    obtain ⟨hl,hr⟩ := Finset.mem_inter.mp hy
    exact Finset.mem_inter.mpr ⟨keys_grow U i 0 hl,keys_grow U i 1 hr⟩
  have hk := grow_card hboth hsub
  rw [Finset.card_insert_of_notMem hn,key_inter,key_inter] at hk
  exact ⟨i,hi,hk⟩

/-- Either a winning layer can grow, or it is full and the
opposite selected shore has odd size, hence can grow a double. -/
theorem grow {X Y : Shore} (he : X.card = Y.card) (hx : X.card ≤ 11) :
    (∃ i ∉ X, majority X < majority (insert i X)) ∨
      (∃ i ∉ Y, doubles Y < doubles (insert i Y)) := by
  by_cases h : majority X < 11
  · exact .inl (increase_majority h)
  have hu := majority_doubles X
  exact .inr (increase_doubles (by omega))

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
