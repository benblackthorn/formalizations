module

public import Cyc22DigitsLabelCentralFlatJetDuoTagConverse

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

namespace DuoPlate

variable {X Z : DuoPlate} {u v h k : F} {N : Keys} {y t : Labels}
  {q : C22ProjectiveRoot} {b c i j : Bool}

variable {s a r d S A R D : F}

theorem half_or_neg (hd : d ≠ 0) : d ∈ tilts true ∨ -d ∈ tilts true := by
  have hm : d ∈ colour true ∪ colour false := by
    rw [colour_complement]
    exact Finset.mem_erase.mpr ⟨hd,Finset.mem_univ _⟩
  rcases Finset.mem_union.mp hm with h|h
  · exact .inl h
  rw [← colour_negative] at h
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
  rw [neg_neg]
  exact .inr hz

theorem anchors_reflect (w : Fin 4) :
    Same (axial w) ((axial w).travel 0 1 0 (-1)) := by
  fin_cases w <;> decide

theorem axis_half (w : Fin 4) (s a r d : F) :
    Same ((axial w).travel s a r d) ((axial w).travel s a r (-d)) := by
  have hh := (anchors_reflect w).travel s a r d
  rw [twice,mul_zero,mul_zero,add_zero,add_zero,mul_one,mul_neg_one] at hh
  exact hh

/-- One representative of each actual column placement,
not half of an unrelated numerical total. -/
theorem axis_represent {w : Fin 4} (hs : Covered X (axial w)) :
    ∃ (s a r d : F), a ≠ 0 ∧ d ∈ tilts true ∧
      Same X ((axial w).travel s a r d) := by
  obtain ⟨s,a,r,d,ha,hd,h⟩ := hs
  rcases half_or_neg hd with hm|hm
  · exact ⟨s,a,r,d,ha,hm,h⟩
  exact ⟨s,a,r,-d,ha,hm,h.trans (axis_half w s a r d)⟩

theorem half_unique (hd : d ∈ tilts true) (hD : D ∈ tilts true)
    (hn : changeKeys r d shiftNeg = changeKeys R D shiftNeg) : d = D := by
  let y : Labels := ![0,5,6]
  have hy : Clean y := by unfold y; decide
  have hh : Sites (changeThree r d y) = Sites (changeThree R D y) :=
    (coordinate_sites r d y).trans (hn.trans (coordinate_sites R D y).symm)
  have hs := (frame_stats (move_clean r (tilt_ne hd) hy)
    (move_clean R (tilt_ne hD) hy) hh).2.1
  rw [change_square,change_square] at hs
  apply recover_tilt hd hD (mul_right_cancel₀ (show sqr y ≠ 0 by unfold y; decide) hs)
  rw [(frame_split true).mpr rfl,mul_zero,mul_zero]

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
