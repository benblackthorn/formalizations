module

public import Cyc22DigitsLabelCentralFlatJetHoleWord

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

open scoped ComplexConjugate
variable {q : C22ProjectiveRoot} {h t r s : F} {y : Labels} {T : Keys}
  {k l : Vec ℂ}

theorem Solid.minus (hk : Solid k) : Solid (-k) := by
  intro i
  rw [Pi.neg_apply,map_neg,hk i]

theorem SteadyVec.minus (hk : SteadyVec q k) : SteadyVec q (-k) := by
  have hz : Steady q 0 := ⟨0,fun _ _ => map_zero _⟩
  intro i
  simpa only [zero_sub,Pi.neg_apply] using Steady.sub hz (hk i)

theorem axis_split (q : C22ProjectiveRoot) (d : Bool)
    (hl : Solid l) (hk : Solid k) (he : axle l (face q d k) = 0) :
    axle l k = 0 ∧ axle l ones = 0 := by
  have hp (i : Fin 3) :
      axle l k i = 0 ∧ axle l ones i = 0 := by
    have hf : br (basisSlot i) l (face q d k) = 0 := by
      rw [← axle_eval,he,act_vanish]
    have hu := (face_split q d (real_slot i) hl hk).mp hf
    rw [← axle_eval,slot_eval,← axle_eval,slot_eval] at hu
    exact hu
  exact ⟨funext (fun i => (hp i).1),funext (fun i => (hp i).2)⟩

/-- A line containing three actual keys cannot have both its
basepoint and J parallel to its direction. -/
theorem no_joint_axis (hy : Clean y) (ht : T.card = 3)
    (hn : ray y r s ≠ 0) (he : T ⊆ chord y r s)
    (hk : axle (ray y r s) (point y r) = 0)
    (hj : axle (ray y r s) ones = 0) : False := by
  obtain ⟨x,hx,hu⟩ := anchor hy ht
  obtain ⟨a,ha⟩ := (axle_parallel hn).mp hk
  obtain ⟨b,hb⟩ := read_line hn (chord_mem.mp (he hx))
  have hl (i : Fin 3) : ray y r s i = ray y r s 0 := by
    simpa only [ones,mul_one] using axle_minors hj i 0
  have hh (i : Fin 3) : point y x i = a*ray y r s 0 + b*ray y r s 0 := by
    rw [hb,ha,hl i]
  apply hu
  funext i
  fin_cases i <;> simp [normal,axle,hh,ones]

theorem face_release (hne : h ≠ t) (hy : Clean y)
    (hk : Solid k) (hs : SteadyVec q k)
    (he : act (face q (choiceAt h t) k) (holeWord q h t y r s) = 0) :
    axle (ray y r s) k = 0 ∧ axle (ray y r s) ones = 0 :=
  axis_split q (choiceAt h t) (solid_ray y r s) hk (by
    exact (hole_axis hne hy (steady_face (choiceAt h t) hs)).mp he)

theorem hole_plus (q : C22ProjectiveRoot) (hne : h ≠ t) (hy : Clean y) (ht : T.card = 3)
    (hn : ray y r s ≠ 0) (he : T ⊆ chord y r s) :
    holeTerm q h t y r s + act ones (holeWord q h t y r s) ≠ 0 := by
  intro hz
  have hp : act (face q (choiceAt h t) (point y r)) (holeWord q h t y r s) = 0 := by
    rw [face_value]
    calc
      _ = -(holeTerm q h t y r s + act ones (holeWord q h t y r s)) := by
        unfold holeTerm lamp
        ring
      _ = 0 := by rw [hz,neg_zero]
  have ha := face_release hne hy (solid_point y r) (steady_point q y r) hp
  exact no_joint_axis hy ht hn he ha.1 ha.2

theorem hole_minus (q : C22ProjectiveRoot) (hne : h ≠ t) (hy : Clean y) (ht : T.card = 3)
    (hn : ray y r s ≠ 0) (he : T ⊆ chord y r s) :
    holeTerm q h t y r s - act ones (holeWord q h t y r s) ≠ 0 := by
  intro hz
  have hp : act (face q (choiceAt h t) (-point y r)) (holeWord q h t y r s) = 0 := by
    rw [face_value]
    calc
      _ = holeTerm q h t y r s - act ones (holeWord q h t y r s) := by
        simp only [holeTerm,lamp,act,Pi.neg_apply]
        ring
      _ = 0 := hz
  have ha := face_release hne hy (solid_point y r).minus (steady_point q y r).minus hp
  refine no_joint_axis hy ht hn he ?_ ha.2
  have hk : axle (ray y r s) (-point y r) = -axle (ray y r s) (point y r) := by
    funext i
    fin_cases i <;> simp [axle] <;> ring
  exact neg_eq_zero.mp (hk.symm.trans ha.1)

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
