module

public import RFT41LogTrim

public section

/- Write and read the retained variables in both directions, over the whole algebra. -/

namespace CyclicLocalizationFragment.LogChart
noncomputable section

variable {I L R A : Type*} [Fintype I] [Fintype L] [DecidableEq I]
  [CommRing R] [CommRing A] [Algebra R A]
variable (F : Frame R I L) (p : L) (a : I)

/-- Ideal of the reduced system after elimination of the fixed coordinate. -/
@[expose] def reducedIdeal := equations (reduced F a (vars R (Rest a) L))

/-- Coordinate algebra without the normalized variable. -/
abbrev FreeAt := Raw R (Rest a) L ⧸ reducedIdeal F a

/-- Universal values of the retained coordinates and inverses. -/
@[expose] def live : Slots (Rest a) L (FreeAt F a) :=
  Ideal.Quotient.mkₐ R (reducedIdeal F a) ∘ vars R (Rest a) L

theorem live_zero (k : L ⊕ Rest a) : reduced F a (live F a) k = 0 := by
  rw [live,← map_reduced]
  exact vanishes (reduced F a (vars R (Rest a) L)) k

theorem live_solves (hp : timeRow F p a) (b : balanced F) :
    solves F p (plug a (live F a)) :=
  (reduced_iff F p a hp b _).mp (live_zero F a)

end
end CyclicLocalizationFragment.LogChart
