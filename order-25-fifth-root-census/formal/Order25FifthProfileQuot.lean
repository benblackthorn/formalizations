module

public import Order25FifthProfileStatement
import Order25FifthProfileLaw
import Order25LinesActor

public section

/- The actual four-term offset quotient embeds into the codebook at each fixed profile. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.ProfileData

open scoped Classical
open LegendrePairs.Order25.Lines.Orbit
  (Config point Same Align Residual same_pull)


private def into (π : Directions) : Phases π → Config :=
  Quot.lift (fun D => point (chart π D)) (fun D E h => (point_read π D E).mpr h)

theorem page_iff (π : Directions) (D E : Offsets) :
    page π D = page π E ↔ strip π D E := by
  constructor
  · intro e
    exact (point_read π D E).mp (congrArg (into π) e)
  · intro h
    exact Quot.sound h

theorem transported {π : Directions} {g : Actor} (a : stabilizes π g)
    {D E : Offsets} (e : strip π D E) : strip π (move g D) (move g E) := by
  have t : Same (chart π D) (chart π E) :=
    ⟨Align.refl _ ,(residual_iff π D E).mpr e⟩
  have u : Residual (pull g π) (raw (move g D)) (raw (move g E)) :=
    (same_pull g t).2
  exact (residual_iff _ _ _).mp (Residual.rebase u (Align.symm a))

/-- The pullback by a profile stabilizer descends to the phase quotient. -/
@[expose]
def onPages (π : Directions) (g : Actor) (a : stabilizes π g) : Phases π → Phases π :=
  Quot.lift (fun D => page π (move g D)) (fun _ _ e => Quot.sound (transported a e))

end LegendrePairs.Order25.FifthCensus.ProfileData
end
