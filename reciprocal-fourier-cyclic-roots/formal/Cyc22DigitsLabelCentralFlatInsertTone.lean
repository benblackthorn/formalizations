module

public import Cyc22DigitsLabelCentralFlatOffering

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Synthesized signal after sign changes and restoration at a chosen residue. -/
abbrev supply (q : C22ProjectiveRoot) (v : F) (N : Keys) (M : Signal) (τ : ℂ) :=
  synth q (restore v (tint N M) 1 τ)

variable {q : C22ProjectiveRoot} {N : Keys} {u v r y z s t : F}

theorem off_hole (q : C22ProjectiveRoot) (N : Keys) (M : Signal) (τ : ℂ) (hr : r ≠ v) :
    (r ∈ N →
      ft q (supply q v N M τ + synth q M) r = 22*M r ∧
      ft q (supply q v N M τ - synth q M) r = 0) ∧
    (r ∉ N →
      ft q (supply q v N M τ + synth q M) r = 0 ∧
      ft q (supply q v N M τ - synth q M) r = (-22)*M r) := by
  rw [ft_add,ft_sub,Pi.add_apply,Pi.sub_apply,supply,ft_synth,ft_synth,restore,ite_eq_right hr,tint]
  constructor
  · intro hn
    rw [ite_eq_left hn]
    constructor <;> ring
  · intro hn
    rw [ite_eq_right hn]
    constructor <;> ring

theorem at_hole (q : C22ProjectiveRoot) (h : v ∉ N) (M : Signal) (τ : ℂ) :
    ft q (supply q v N M τ + synth q M) v = 11*τ ∧
    ft q (supply q v N M τ - synth q M) v = 11*(τ-2*M v) := by
  rw [ft_add,ft_sub,Pi.add_apply,Pi.sub_apply,supply,ft_synth,ft_synth,restore,ite_eq_left rfl,
    tint,ite_eq_right h]
  constructor <;> ring

theorem supplied_zero (q : C22ProjectiveRoot) (v : F) (N : Keys) (M : Signal)
    (τ : ℂ) (x : F) :
    supply q v N M τ x = 0 ↔ τ = offer q v (tint N M) x := by
  have he := restore_eval q v (tint N M) 1 τ x
  rw [one_mul] at he
  change supply q v N M τ x * capWave q (v*x) = _ at he
  constructor
  · intro hz
    rw [hz,zero_mul] at he
    exact sub_eq_zero.mp he.symm
  · intro h
    rw [h,sub_self] at he
    rw [h]
    exact (mul_eq_zero.mp he).resolve_right (capWave_ne _ _)

theorem supplied_channels (m : Marks u v N) (hyz : y ≠ z)
    (he : request q N u v y z s = request q N u v y z t) :
    MarkedChannels q ({s,t} : Keys)ᶜ N u v y z
      (supply q v N (pulseAt q u y z) (request q N u v y z s))
      (synth q (pulseAt q u y z)) := by
  have hn : ¬((1 : ℂ) = 0 ∧ (-1 : ℂ) = 0) := fun h => one_ne_zero h.1
  refine ⟨?_,twin_support _ _ _ _ _ _,?_,?_,fun e => twin_active q u hyz hn e.2⟩
  · intro x hx
    apply Finset.mem_compl.mpr
    intro hm
    apply hx
    rw [supplied_zero]
    rcases Finset.mem_insert.mp hm with e|e
    · rw [e]
    · rw [Finset.mem_singleton.mp e]
      exact he
  · intro r hr
    have h := not_or.mp (mt Finset.mem_insert.mpr (Finset.mem_compl.mp hr))
    exact ((off_hole q N _ _ h.1).2 h.2).1
  · intro r hr
    rcases Finset.mem_insert.mp hr with hr'|hr'
    · subst r
      rw [((off_hole q N _ _ m.apart).2 m.un).2,(pulse_zero q u hyz u).mpr rfl,mul_zero]
    · have h : r ≠ v := fun e => m.vn (e ▸ hr')
      exact ((off_hole q N _ _ h).1 hr').2

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
