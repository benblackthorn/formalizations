module

public import Cyc22DigitsLabelCentralFlatJetUncut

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

/-- Triple pulled back by an inverse translation and dilation. -/
abbrev pull (h b : F) (y : Labels) : Labels := fun i => (y i-h)/b
/-- Choice between the straight and skew starting rows. -/
abbrev seedRow (e : Bool) := if e then straight 1 else skewBase
/-- Starting offset one or five selected by the orientation bit. -/
abbrev seedOffset (e : Bool) : F := if e then 1 else 5
/-- Starting scale one or nine selected by the orientation bit. -/
abbrev seedScale (e : Bool) : F := if e then 1 else 9

theorem seed_spec (e : Bool) :
    Clean (seedRow e) ∧ mean (seedRow e) = 0 ∧ seedScale e ≠ 0 ∧
      Sites (changeThree (seedOffset e) (seedScale e) (seedRow e)) = Sites (frame e) := by
  cases e <;> decide

theorem coordinate_sites (h b : F) (x : Labels) :
    Sites (changeThree h b x) = changeKeys h b (Sites x) := by
  simp only [Sites,changeKeys,changeThree,Finset.image_insert,Finset.image_singleton]

theorem coordinate_twice (h a k b : F) (x : Labels) :
    changeThree h a (changeThree k b x) = changeThree (h+a*k) (a*b) x := by
  funext i
  unfold changeThree changeKey
  ring

theorem recorded (e : Bool) (p : F × F) :
    Sites (changeThree (p.1+p.2*seedOffset e) (p.2*seedScale e) (seedRow e)) =
      Sites (routed e p) := by
  rw [← coordinate_twice,coordinate_sites,(seed_spec e).2.2.2,routed,coordinate_sites]

variable {h b : F} {x y t : Labels}

theorem seed_exists (hy : Clean y) :
    ∃ (e : Bool) (b : F), b ≠ 0 ∧
      Sites (changeThree (mean y) b (seedRow e)) = Sites y := by
  obtain ⟨_,⟨e,p,hp,rfl⟩,he⟩ := frame_exists (trays_mem.mpr (three_keys hy))
  obtain ⟨hs,hm,ha,_⟩ := seed_spec e
  have hb := mul_ne_zero (tilt_ne (routing hp)) ha
  have hx := (recorded e p).trans he
  have hk := (frame_stats (move_clean _ hb hs) hy hx).1
  rw [change_mean,hm,mul_zero,add_zero] at hk
  exact ⟨e,p.2*seedScale e,hb,by rw [← hk]; exact hx⟩

theorem pull_back (h : F) (hb : b ≠ 0) (x : Labels) :
    changeThree h b (pull h b x) = x := by
  funext i
  exact (changeEquiv h hb).apply_symm_apply (x i)

theorem pull_clean (h : F) (hb : b ≠ 0) (hx : Clean x) : Clean (pull h b x) := by
  have he : Clean (changeThree h b (pull h b x)) := by rw [pull_back h hb]; exact hx
  exact ⟨fun e => he.1 (congrArg (changeKey h b) e),
    fun e => he.2.1 (congrArg (changeKey h b) e),
    fun e => he.2.2 (congrArg (changeKey h b) e)⟩

theorem pull_mean (hb : b ≠ 0) {z : F} (hm : mean x = h+b*z) :
    mean (pull h b x) = z := by
  have he : h+b*mean (pull h b x) = h+b*z := by rw [← change_mean,pull_back h hb,hm]
  exact mul_left_cancel₀ hb (add_left_cancel he)

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
