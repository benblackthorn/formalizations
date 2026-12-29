module

public import Cyc22ReversePaleyLead

/-! Recover the original Fits guard even when both column tags occur at a residue. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Mirror
open TwoDouble TwoDouble.Seed
open scoped Classical

attribute [local instance] primeFact

/-- Equal triples for width eight and two equal pairs otherwise. -/
@[expose] def window (c : ℕ) (E D : Keys) : Prop :=
  if c = 8 then Trine E D else Paired E D

/-- Ten positions partitioned into layers satisfying the corresponding window condition. -/
@[expose] def Layer (c : ℕ) (V : Shore) : Prop :=
  ∃ u v : Fin 2, u ≠ v ∧ (keys V u).card = c ∧ (keys V v).card = 10-c ∧
    window c (keys V u)ᶜ (keys V v)

theorem layer_data {c : ℕ} {U V : Shore} {u v : Fin 2}
    (hc : c = 8 ∨ c = 7) (h : paleyRows U) (hu : u ≠ v)
    (hn : (keys V u).card = c) (hm : (keys V v).card = 10-c) :
    V.card = 10 ∧ majority V = c ∧ Fits (U,V) := by
  obtain ⟨_,hx,hy⟩ := paley_no_double h
  obtain ⟨ha,hb,hj⟩ := colour_sizes V hu
  have hl := Finset.card_le_card
    (show keys V u ∩ keys V v ⊆ keys V v from fun _ hi => (Finset.mem_inter.mp hi).2)
  have hd : doubles V ≤ 10-c := by omega
  refine ⟨by omega,by omega,?_⟩
  change majority U + doubles V ≤ V.card ∧ doubles U + majority V ≤ V.card
  constructor <;> omega

theorem physical_window {q : C22ProjectiveRoot} {c : ℕ} {U V : Shore} {u v : Fin 2}
    (hc : c = 8 ∨ c = 7) (h : paleyRows U) (hu : u ≠ v)
    (hn : (keys V u).card = c) (hm : (keys V v).card = 10-c) :
    0 < loss q (sites (U,V)) ↔ window c (keys V u)ᶜ (keys V v) := by
  obtain ⟨_,_,_,_,hr,hb,z,hy⟩ := h
  have he : ((keys V u)ᶜ).card = 11-c := by rw [Finset.card_compl,ZMod.card,hn]
  rcases hc with rfl | rfl
  · rw [window,ite_eq_left rfl]
    exact eight_iff hr hu hb z hy he
  rw [window,ite_eq_right (by decide : (7:ℕ) ≠ 8)]
  exact seven_iff hr hu hb z hy he hm

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley
