module

public import Order25LinesStationary
public import Order25LinesAverage

/-! Sum fixed phase classes over the stable direction assignments. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit

open Order25.RowIncidence.Geometry (Labels read Q)

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open scoped Classical

/-- The finite phase quotient inherits its enumeration from the surjective offset projection. -/
@[instance_reducible] noncomputable def offsetFinite (π : Profile) : Fintype (Q π) :=
  Fintype.ofSurjective (project π) (project_onto π)

attribute [local instance] offsetFinite

/-- Count on the same carrier and with the same orientation as
    FourByFour.fibre_average. There is no count for an unstable label. -/
theorem fixed_card (g : Gamma) :
    FourByFour.fixed act g = Fintype.card (Live g) := by
  calc
    _ = Fintype.card (Hits g) := by
      unfold FourByFour.fixed Hits
      rw [Fintype.card_subtype,← Finset.sum_filter]; simp
    _ = _ := (Fintype.card_congr (stationaryEquiv g)).symm

theorem fixed_labelled (g : Gamma) :
    FourByFour.fixed act g =
      ∑ L : Labels, Fintype.card {z : Q (read L) // Stable g L ∧ Returns g L z} := by
  rw [fixed_card]
  unfold Live
  rw [Fintype.card_sigma]

/-- Count the phase classes returned to themselves over the specified normalized labels. -/
@[expose]
noncomputable def mass (g : Gamma) (L : Labels) : ℕ :=
  Fintype.card {z : Q (read L) // Returns g L z}

/-- Stable profiles paired with a phase class fixed under the substitution. -/
abbrev StableRooms (g : Gamma) :=
  Σ L : {L : Labels // Stable g L}, {z : Q (read L.val) // Returns g L.val z}

/-- Group the fixed phase classes by their stable profile. -/
def sortRooms (g : Gamma) : Live g ≃ StableRooms g where
  toFun t := ⟨⟨t.1,t.2.property.1⟩,⟨t.2.val,t.2.property.2⟩⟩
  invFun t := ⟨t.1.val,⟨t.2.val,t.1.property,t.2.property⟩⟩
  left_inv := by rintro ⟨L,⟨z,h⟩⟩; rfl
  right_inv := by rintro ⟨⟨L,h⟩,⟨z,hz⟩⟩; rfl

theorem fixed_stable (g : Gamma) :
    FourByFour.fixed act g = ∑ L : {L : Labels // Stable g L}, mass g L.val := by
  rw [fixed_card,Fintype.card_congr (sortRooms g)]
  unfold StableRooms mass
  rw [Fintype.card_sigma]

theorem fixed_sum (g : Gamma) :
    FourByFour.fixed act g =
      ∑ L : Labels, if Stable g L then mass g L else 0 := by
  rw [fixed_labelled]
  refine Finset.sum_congr rfl ?_
  intro L _
  by_cases h : Stable g L
  · rw [ite_eq_left h]
    unfold mass
    simp only [Fintype.card_subtype,h,true_and]
  · rw [ite_eq_right h]
    rw [Fintype.card_subtype]
    simp [h]

theorem labelled_average :
    (∑ g : Gamma, ∑ L : Labels, if Stable g L then mass g L else 0) =
      2400 * Fintype.card Classes := by
  simpa only [fixed_sum] using actual_average

end LegendrePairs.Order25.Lines.Orbit
