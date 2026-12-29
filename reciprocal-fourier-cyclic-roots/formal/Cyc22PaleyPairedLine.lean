module

public import Cyc22PaleyPairedProbe
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {X C D : Keys} {y w h : F} {A B : Signal}

/-- The same two coefficients must work at every omitted majority site. -/
theorem paired_line (hn : y ≠ w) (s : OneHole C D h)
    (v : ChannelsAt q X {y,w} C D A B) :
    ShiftLine q (recentre h C) (recentre h D) (reflectKeys y Xᶜ) (w-y)
      (B y * capWave q (h*y)) (B w * capWave q (h*w)) (ft q A h) := by
  intro t ht
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
  have he := signed_probe_eq s.separate s.all_but v (Finset.mem_compl.mp hx)
  simp only [pair_probe q hn v.right,Finset.sum_add_distrib] at he
  rw [add_sub_add_comm,one_term,one_term] at he
  rw [show y-x+(w-y) = w-x by ring]
  exact he

theorem both_pulses (v : ChannelsAt q X {y,w} C D A B)
    (hs : ∀ z ∈ ({y,w} : Keys), ChannelsAt q X {z} C D A B → False) :
    B y ≠ 0 ∧ B w ≠ 0 := by
  constructor
  · intro hy
    apply hs w (by simp)
    refine ⟨v.left,?_,v.plus,v.minus,v.nontrivial⟩
    intro i hi
    rcases Finset.mem_insert.mp (v.right i hi) with rfl|hw
    · exact (hi hy).elim
    · exact hw
  · intro hw
    apply hs y (by simp)
    refine ⟨v.left,?_,v.plus,v.minus,v.nontrivial⟩
    intro i hi
    rcases Finset.mem_insert.mp (v.right i hi) with h|h
    · exact Finset.mem_singleton.mpr h
    · exact (hi ((Finset.mem_singleton.mp h).symm ▸ hw)).elim

theorem two_pulse_colour (hn : y ≠ w) (s : OneHole C D h)
    (v : ChannelsAt q X {y,w} C D A B) (hw : B w ≠ 0) (hx : X.card = 6) :
    ∃ c, recentre h C = colour c ∧ recentre h D = colour (!c) :=
  shift_forces_colour s.origin (paired_line hn s v)
    (mul_ne_zero hw (capWave_ne _ _)) (sub_ne_zero.mpr hn.symm)
    (by rw [reflect_card,key_compl,hx])

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
