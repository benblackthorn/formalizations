module

public import Cyc22DigitsLabelCentralFlatJetDuo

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

variable {u v h k x : F} {N : Keys}

theorem high_mem : x ∈ highSide h k N ↔ x ≠ h ∧ x ≠ k ∧ x ∉ N := by
  simp only [highSide,Finset.mem_compl,Finset.mem_insert,not_or]

theorem low_mem : x ∈ lowSide u v N ↔ x = u ∨ x = v ∨ x ∈ N := by
  simp only [lowSide,Finset.mem_insert]

theorem Duo.hi (m : Duo u v h k N) : u ∈ highSide h k N :=
  high_mem.mpr ⟨m.uh,m.uk,m.un⟩

theorem Duo.gap (m : Duo u v h k N) :
    h ∉ highSide h k N ∧ h ∉ lowSide u v N := by
  rw [high_mem,low_mem]
  exact ⟨fun e => e.1 rfl,fun e => e.elim m.uh.symm (fun a => a.elim m.vh.symm m.hn)⟩

theorem Duo.doubles (m : Duo u v h k N) : highSide h k N ∩ lowSide u v N = {u,v} := by
  ext r
  rw [Finset.mem_inter,low_mem,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨hr,hr'⟩
    rcases hr' with hu|hv
    · exact Or.inl hu
    exact Or.inr (hv.resolve_right (high_mem.mp hr).2.2)
  rintro (rfl|rfl)
  · exact ⟨m.hi,.inl rfl⟩
  exact ⟨m.rev.hi,.inr (.inl rfl)⟩

theorem Duo.holes (m : Duo u v h k N) :
    (highSide h k N ∪ lowSide u v N)ᶜ = {h,k} := by
  ext r
  rw [Finset.mem_compl,Finset.mem_union,high_mem,low_mem,Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · intro e
    by_contra he
    obtain ⟨rh,rk⟩ := not_or.mp he
    exact e (.inl ⟨rh,rk,fun hr => e (.inr (.inr (.inr hr)))⟩)
  rintro (rfl|rfl)
  · exact fun e => e.elim (fun a => a.1 rfl)
      (fun a => a.elim m.uh.symm (fun b => b.elim m.vh.symm m.hn))
  exact fun e => e.elim (fun a => a.2.1 rfl)
    (fun a => a.elim m.uk.symm (fun b => b.elim m.vk.symm m.kn))

theorem Duo.cover (m : Duo u v h k N) :
    (highSide h k N ∪ lowSide u v N).card = 9 := by
  have he := congrArg Finset.card m.holes
  rw [Finset.card_compl,ZMod.card,Finset.card_pair m.hk] at he
  omega

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
