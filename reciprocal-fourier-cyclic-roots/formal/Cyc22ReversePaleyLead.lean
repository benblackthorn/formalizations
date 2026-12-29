module

public import Cyc22ReversePaleyDirected

/-! The original row chart is both onto the Paley branch and injective. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Mirror
open TwoDouble TwoDouble.Seed
open scoped Classical

attribute [local instance] primeFact

theorem lead_onto (U : Shore) : paleyRows U ↔ ∃ p ∈ directed, lead p = U := by
  constructor
  · rintro ⟨s,t,a,b,hr,hb,hz,hy⟩
    have hm : copy a b largeRow = keys U s := by
      apply pull_injective a hb
      rw [pull_copy_id _ hb,bigger hz,hy]
    have hn : copy a b short = keys U t := by
      apply pull_injective a hb
      rw [pull_copy_id _ hb,hy]
    exact ⟨(s,a,b),(in_directed _).mpr hb,tag_build hr hm hn⟩
  rintro ⟨p,hp,rfl⟩
  exact ⟨_,_,_,_,colour_ne p.1,(in_directed p).mp hp,lead_layout hp,(lead_keys hp).2⟩

theorem lead_inj {p r : Directed} (hp : p ∈ directed) (hr : r ∈ directed)
    (h : lead p = lead r) : p = r := by
  have hz := lead_layout hp
  have hy := (lead_keys hp).2
  rw [h] at hz hy
  obtain ⟨ha,hb,hc⟩ := unique_row (colour_ne p.1) (colour_ne r.1)
    ((in_directed _).mp hp) ((in_directed _).mp hr) hz (lead_layout hr) hy (lead_keys hr).2
  exact Prod.ext ha (Prod.ext hb hc)

theorem side_order {c : ℕ} {V : Shore} (hv : V.card = 10) (hm : majority V = c) :
    ∃ u v : Fin 2, u ≠ v ∧ (keys V u).card = c ∧ (keys V v).card = 10-c := by
  obtain ⟨ha,hb,_⟩ := colour_sizes V (show (0 : Fin 2) ≠ 1 by decide)
  by_cases h : (keys V 0).card = c
  · exact ⟨0,1,by decide,h,by omega⟩
  exact ⟨1,0,by decide,by omega,by omega⟩

theorem heavier_unique {V : Shore} {u v i j : Fin 2} (hu : u ≠ v) (hi : i ≠ j)
    (hp : (keys V v).card < (keys V u).card)
    (hr : (keys V j).card < (keys V i).card) : u = i ∧ v = j := by
  by_cases h : u = i
  · exact ⟨h,by omega⟩
  have hx : u = j := by omega
  have hy : v = i := by omega
  rw [hx,hy] at hp
  omega

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley
