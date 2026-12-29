module

public import Cyc22EraseSquareRoom
public import Cyc22EraseSplitHole
public import Cyc22EraseSplitOne

public section

/- The entire fitting wall, not just the moving part. No witness
   with full support or even a singularity is supplied. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
open scoped Classical
open Split

variable {q : ℂ} {A V : Finset G}

private theorem exclude_pair (hq : IsPrimitiveRoot q 22) (cv : V.card = 11)
    (cw : (Aᶜ).card = 11) (defect : 2 ≤ dim q A V)
    (mix : ∀ d, 0 < (layer Aᶜ d).card)
    (b : Bool) (s : (layer V b).card = 2)
    (zero : (Split.paired Aᶜ).card = 0) : False := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (layer V b).card by rw [s]; decide)
  have bound := Split.Disjoint.delete_one hq A V zero cw cv mix b i hi
  rw [s] at bound
  exact (by decide : ¬ (2:ℕ) + 1 ≤ 2) ((Nat.add_le_add_right defect 1).trans bound)

theorem fitting_eleven (hq : IsPrimitiveRoot q 22) (ca : A.card = 11) (cv : V.card = 11)
    (fit : Cyc22.Rect.Grading.fitsBoth (A,V)) :
    10 ≤ (subFourier q A V).rank := by
  by_contra bad
  have rk := read_rank q A V
  have below := lt_of_not_ge bad
  have defect : 2 ≤ dim q A V := by linarith only [rk,cv,below]
  obtain ⟨one,two⟩ := fitted_room hq ca cv fit defect
  have back := flipped_defect q ca cv defect
  obtain ⟨cw,_,_⟩ := size_eleven ca
  obtain ⟨ct,pair,bits⟩ := size_eleven cv
  have rev (b : Bool) : (layer A (!b)).card = (layer Aᶜ b).card := by
    have h := (size_eleven cw).2.2 b
    rwa [compl_compl] at h
  have mix (b : Bool) : 0 < (layer Aᶜ b).card := by
    have h := two b
    exact lt_of_lt_of_le (show 0 < (2:ℕ) by decide) ((Nat.le_add_right _ _).trans h)
  have other (b : Bool) : 0 < (layer Vᶜ b).card := by
    have h := one (!b)
    have z := bits (!b)
    rw [Bool.not_not] at z
    rw [z]
    exact lt_of_lt_of_le (show 0 < (2:ℕ) by decide) ((Nat.le_add_right _ _).trans h)
  have cap := difference hq A V (cv.trans cw.symm) cv.le
  have sw := twice_width Aᶜ
  have sv := twice_width V
  rw [cv, Nat.sub_self, Nat.sub_zero] at cap
  have h := shapes V Aᶜ (by linarith only [sv,cv]) (by linarith only [sw,cw])
    (one (smallBit V)) (two (smallBit Aᶜ)) (defect.trans cap)
  unfold Hard at h
  rcases h with (⟨s,_,zero⟩ | ⟨s,t,u⟩) | (⟨s,_,zero⟩ | ⟨s,t,u⟩)
  · exact exclude_pair hq cv cw defect mix (smallBit V) s zero
  · exact Split.Trace.no_triple hq defect cv cw u (smallBit V) (smallBit Aᶜ) s t
  · exact exclude_pair hq ca ct back other (!(smallBit Aᶜ))
      ((rev (smallBit Aᶜ)).trans s) (pair.trans zero)
  · exact Split.Trace.no_triple hq back ca ct (pair.le.trans u) (!(smallBit Aᶜ)) (!(smallBit V))
      ((rev (smallBit Aᶜ)).trans s) ((bits (smallBit V)).trans t)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
