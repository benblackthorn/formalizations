module

public import Cyc22DigitsLabelCentralFlatJetFace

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

/-- Normal obtained from the all-ones vector and a signed point. -/
abbrev normal (y : Labels) (r : F) := axle ones (point y r)
/-- Directed difference of the signed point vectors at two residues. -/
abbrev ray (y : Labels) (r s : F) := point y s - point y r
/-- Collinearity of the two rays from a common signed point. -/
abbrev incident (y : Labels) (r s x : F) := axle (ray y r s) (ray y r x) = 0
/-- Vanishing brackets of the all-ones vector with each pair of signed points. -/
abbrev Coupled (y : Labels) (T : Keys) :=
  ∀ r ∈ T, ∀ s ∈ T, br ones (point y r) (point y s) = 0
/-- Containment of all selected sites on a line with nonzero direction. -/
abbrev RowLine (y : Labels) (T : Keys) :=
  ∃ r ∈ T, ∃ s ∈ T, ray y r s ≠ 0 ∧ ∀ x ∈ T, incident y r s x
/-- Containing line with nonzero bracket against its base point and the ones vector. -/
abbrev Secant (y : Labels) (T : Keys) :=
  ∃ r ∈ T, ∃ s ∈ T, br (ray y r s) (point y r) ones ≠ 0 ∧ ∀ x ∈ T, incident y r s x

variable {y : Labels} {T : Keys} {r s : F}

theorem site_slot {x : F} (hx : x ∈ Sites y) : ∃ i, y i = x := by
  simp only [Sites,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with e|e|e
  · exact ⟨0,e.symm⟩
  · exact ⟨1,e.symm⟩
  · exact ⟨2,e.symm⟩

theorem anchor (hy : Clean y) (ht : T.card = 3) :
    ∃ r ∈ T, normal y r ≠ 0 := by
  by_contra hn
  apply C22Digits.Center.no_flat_columns ht (three_keys hy)
  intro u hu v hv r hr
  obtain ⟨i,rfl⟩ := site_slot hu
  obtain ⟨j,rfl⟩ := site_slot hv
  have he : axle ones (point y r) = 0 := not_ne_iff.mp (fun h => hn ⟨r,hr,h⟩)
  have hp : point y r i = point y r j := by
    simpa only [ones,one_mul] using (axle_minors he i j).symm
  exact hp

theorem separated (hy : Clean y) (ht : T.card = 3) :
    ∃ r ∈ T, ∃ s ∈ T, ray y r s ≠ 0 := by
  by_contra hn
  apply C22Digits.Center.no_flat ht (three_keys hy)
  intro r hr s hs u hu
  obtain ⟨i,rfl⟩ := site_slot hu
  have he : point y s - point y r = 0 :=
    not_ne_iff.mp (fun h => hn ⟨r,hr,s,hs,h⟩)
  exact congrFun (sub_eq_zero.mp he).symm i

theorem coupled_of_word {b : Vec ℂ} (hb : b ≠ 0)
    (hj : act ones b = 0) (hk : ∀ x ∈ T, act (point y x) b = 0) :
    Coupled y T :=
  fun _ hr _ hs => three_zero hb hj (hk _ hr) (hk _ hs)

theorem normal_read (y : Labels) (r x : F) :
    act (point y x) (normal y r) = br ones (point y r) (point y x) := by
  rw [normal,axle_eval,← br_rotate (point y x) ones (point y r)]

theorem ray_sign (y : Labels) (r s : F) :
    br (ray y r s) (point y r) ones = -br ones (point y r) (point y s) := by
  simp only [ray,br,Pi.sub_apply]
  ring

theorem secant_off (p : Secant y T) : ¬Coupled y T := by
  obtain ⟨r,hr,s,hs,hn,_⟩ := p
  intro h
  exact hn ((ray_sign y r s).trans (by rw [h _ hr _ hs,neg_zero]))

theorem secant_line (p : Secant y T) : RowLine y T := by
  obtain ⟨r,hr,s,hs,hn,h⟩ := p
  exact ⟨r,hr,s,hs,fun e => hn (by rw [e]; simp [br]),h⟩

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
