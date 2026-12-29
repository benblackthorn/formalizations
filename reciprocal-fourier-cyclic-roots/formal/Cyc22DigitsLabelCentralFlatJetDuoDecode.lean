module

public import Cyc22DigitsLabelCentralFlatJetDuoSupport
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

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {C D : Keys} {u v h k : F}

theorem duo_from_keys (huv : u ≠ v) (hhk : h ≠ k)
    (hi : C ∩ D = {u,v}) (ho : (C ∪ D)ᶜ = {h,k})
    (hl : 4 ≤ D.card) (hu : D.card ≤ 5) :
    Duo u v h k (D \ C) ∧ C = highSide h k (D \ C) ∧ D = lowSide u v (D \ C) := by
  have hor (r : F) : r ∉ C ∪ D ↔ r = h ∨ r = k := by
    rw [← Finset.mem_compl,ho,Finset.mem_insert,Finset.mem_singleton]
  have hir (r : F) : r ∈ C ∩ D ↔ r = u ∨ r = v := by
    rw [hi,Finset.mem_insert,Finset.mem_singleton]
  have h₁ := Finset.mem_inter.mp ((hir u).mpr (Or.inl rfl))
  have h₂ := Finset.mem_inter.mp ((hir v).mpr (Or.inr rfl))
  have h₃ := (hor h).mpr (Or.inl rfl)
  have h₄ := (hor k).mpr (Or.inr rfl)
  have hp := Finset.card_sdiff_add_card_inter D C
  rw [Finset.inter_comm D C,hi,Finset.card_pair huv] at hp
  refine ⟨⟨huv,hhk,?_,?_,?_,?_,?_,?_,?_,?_,by omega,by omega⟩,?_,?_⟩
  · exact fun e => h₃ (Finset.mem_union.mpr (.inl (e ▸ h₁.1)))
  · exact fun e => h₄ (Finset.mem_union.mpr (.inl (e ▸ h₁.1)))
  · exact fun e => h₃ (Finset.mem_union.mpr (.inl (e ▸ h₂.1)))
  · exact fun e => h₄ (Finset.mem_union.mpr (.inl (e ▸ h₂.1)))
  · exact fun e => (Finset.mem_sdiff.mp e).2 h₁.1
  · exact fun e => (Finset.mem_sdiff.mp e).2 h₂.1
  · exact fun e => h₃ (Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mp e).1))
  · exact fun e => h₄ (Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mp e).1))
  · ext r
    have he := hor r
    rw [Finset.mem_union] at he
    rw [high_mem,Finset.mem_sdiff]
    tauto
  ext r
  have he := hir r
  rw [Finset.mem_inter] at he
  rw [low_mem,Finset.mem_sdiff]
  tauto

theorem duo_from_sizes (hi : (C ∩ D).card = 2) (ho : ((C ∪ D)ᶜ).card = 2)
    (hl : 4 ≤ D.card) (hu : D.card ≤ 5) :
    ∃ u v h k, Duo u v h k (D \ C) ∧
      C = highSide h k (D \ C) ∧ D = lowSide u v (D \ C) := by
  obtain ⟨u,v,huv,he⟩ := Finset.card_eq_two.mp hi
  obtain ⟨h,k,hhk,hf⟩ := Finset.card_eq_two.mp ho
  exact ⟨u,v,h,k,duo_from_keys huv hhk he hf hl hu⟩

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
