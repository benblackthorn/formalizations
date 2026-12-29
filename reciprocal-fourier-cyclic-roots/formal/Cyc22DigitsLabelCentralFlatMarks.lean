module

public import Cyc22DigitsLabelCentralFlatPairRank
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Mark the actual double u and actual hole v, in that order.
N contains exactly the negative singletons, never the double. -/
structure Marks (u v : F) (N : Keys) : Prop where
  apart : u ≠ v
  un : u ∉ N
  vn : v ∉ N

/-- Residues outside the keys and the marked value. -/
abbrev bright (v : F) (N : Keys) : Keys := (insert v N : Keys)ᶜ
/-- Key set enlarged by the other marked value. -/
abbrev dark (u : F) (N : Keys) : Keys := insert u N

variable {u v : F} {N : Keys}

theorem mark_inter (m : Marks u v N) : bright v N ∩ dark u N = {u} := by
  ext r
  simp only [bright,dark,Finset.mem_inter,Finset.mem_compl,Finset.mem_insert,
    Finset.mem_singleton]
  exact ⟨fun h => h.2.resolve_right fun e => h.1 (.inr e),
    fun e => ⟨by rw [e]; exact not_or.mpr ⟨m.apart,m.un⟩,.inl e⟩⟩

theorem mark_hole (m : Marks u v N) : (bright v N ∪ dark u N)ᶜ = {v} := by
  ext r
  simp only [bright,dark,Finset.mem_union,Finset.mem_compl,Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · intro h
    by_contra he
    apply h
    exact .inl (fun hx => h (.inr (.inr (hx.resolve_left he))))
  · rintro rfl
    exact fun h => (h.resolve_left (fun e => e (.inl rfl))).elim m.apart.symm m.vn

theorem mark_neg (m : Marks u v N) : dark u N \ bright v N = N := by
  ext r
  simp only [bright,dark,Finset.mem_sdiff,Finset.mem_compl,Finset.mem_insert,not_not]
  exact ⟨fun h => h.1.elim (fun e => h.2.resolve_left fun f => m.apart (e.symm.trans f)) id,
    fun hr => ⟨.inr hr,.inr hr⟩⟩

theorem mark_cover (m : Marks u v N) : (bright v N ∪ dark u N).card = 10 := by
  have h := congrArg Finset.card (mark_hole m)
  rw [Finset.card_compl,ZMod.card,Finset.card_singleton] at h
  omega

theorem mark_recover {C D : Keys} (hi : C ∩ D = {u}) (ho : (C ∪ D)ᶜ = {v}) :
    Marks u v (D \ C) ∧ C = bright v (D \ C) ∧ D = dark u (D \ C) := by
  have hu : u ∈ C ∧ u ∈ D := Finset.mem_inter.mp (by rw [hi]; exact Finset.mem_singleton_self _)
  have hv : v ∉ C ∪ D := Finset.mem_compl.mp (by rw [ho]; exact Finset.mem_singleton_self _)
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · rintro rfl
    exact hv (Finset.mem_union.mpr (.inl hu.1))
  · exact fun e => (Finset.mem_sdiff.mp e).2 hu.1
  · exact fun e => hv (Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mp e).1))
  · ext r
    have h : r ∉ C ∪ D ↔ r = v := by rw [← Finset.mem_compl,ho,Finset.mem_singleton]
    rw [bright,Finset.mem_compl,Finset.mem_insert,← h,Finset.mem_union,Finset.mem_sdiff]
    tauto
  · ext r
    have h : r ∈ C ∩ D ↔ r = u := by rw [hi,Finset.mem_singleton]
    rw [dark,Finset.mem_insert,← h,Finset.mem_inter,Finset.mem_sdiff]
    tauto

/-- The complement changes which site is doubled, not the
negative singleton set. Its majority parity also changes. -/
theorem marked_flip (c : Bool) (u v : F) (N : Keys) :
    (place c (bright v N) (dark u N))ᶜ = place (!c) (bright u N) (dark v N) := by
  rw [place_flip]
  simp only [bright,dark,compl_compl]

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
