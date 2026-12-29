module

public import Cyc22ReverseParityOrder
import Cyc22SixPowerOrient
public import Cyc22PaleyEightNoSpareFourTransform

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace FourCut

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror
  (FaultAt)

/-- The two signed zero conditions have a nonzero relation on
these four particular layers. -/
abbrev Holds := @FaultAt

variable {q : C22ProjectiveRoot} {X Y C D : Keys} {A B : Signal}

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixPower
  renaming exchange_columns → switch_sign

theorem Holds.swap (v : Holds q X Y C D) : Holds q X Y D C := by
  obtain ⟨A,B,w⟩ := v
  exact ⟨A,-B,switch_sign w⟩

namespace Chart

variable (k : Chart)

theorem within_iff :
    Within (pullKeys k.row X) (k.pull q A) ↔ Within X A := by
  constructor
  · intro h l hl
    have t : k.pull q A (k.row.symm l) ≠ 0 := by
      rw [pull,k.row.apply_symm_apply]
      exact mul_ne_zero (capWave_ne _ _) hl
    simpa only [pull_mem,k.row.apply_symm_apply] using h _ t
  intro h x hx
  rw [pull_mem]
  exact h _ (fun e => hx (by rw [pull,e,mul_zero]))

theorem zeros_iff :
    Zeros (pullKeys k.col C) (ft q (k.pull q A)) ↔ Zeros C (ft q A) := by
  constructor
  · intro h l hl
    have e := h (k.col.symm l) (by rw [pull_mem,k.col.apply_symm_apply]; exact hl)
    rw [pull_ft,k.col.apply_symm_apply] at e
    exact (mul_eq_zero.mp e).resolve_left (capWave_ne _ _)
  intro h v hv
  rw [pull_ft,h _ ((pull_mem k.col C v).mp hv),mul_zero]

theorem channel_iff :
    ChannelsAt q (pullKeys k.row X) (pullKeys k.row Y)
      (pullKeys k.col C) (pullKeys k.col D) (k.pull q A) (k.pull q B) ↔
    ChannelsAt q X Y C D A B := by
  constructor
  · intro w
    have a := w.plus
    have b := w.minus
    rw [← k.pull_sum] at a
    rw [← k.pull_diff] at b
    refine ⟨k.within_iff.mp w.left,k.within_iff.mp w.right,
      k.zeros_iff.mp a,k.zeros_iff.mp b,?_⟩
    rintro ⟨rfl,rfl⟩
    exact w.nontrivial ⟨k.pull_zero q,k.pull_zero q⟩
  intro w
  refine ⟨k.within_iff.mpr w.left,k.within_iff.mpr w.right,?_,?_,?_⟩
  · rw [← k.pull_sum,k.zeros_iff]
    exact w.plus
  · rw [← k.pull_diff,k.zeros_iff]
    exact w.minus
  rintro ⟨a,b⟩
  exact w.nontrivial ⟨k.pull_injective q (a.trans (k.pull_zero q).symm),
    k.pull_injective q (b.trans (k.pull_zero q).symm)⟩

theorem holds_iff :
    Holds q (pullKeys k.row X) (pullKeys k.row Y)
      (pullKeys k.col C) (pullKeys k.col D) ↔ Holds q X Y C D := by
  constructor
  · rintro ⟨G,H,w⟩
    refine ⟨k.push q G,k.push q H,k.channel_iff.mp ?_⟩
    rwa [pull_push,pull_push]
  rintro ⟨G,H,w⟩
  exact ⟨_,_,k.channel_iff.mpr w⟩

end Chart

end FourCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
