module

public import Order25OrbitDigitBallot
public import Order25LabelsDigitTag

public section

/- Keep the flipped axis order distinct from the existential test
   against the very same originally decoded index. -/
namespace LegendrePairs.QuinticTranslation.DigitSix.Support


theorem mirror_code (n : Fin 6) :
    code (mirror n) = ((code n).1,(code n).2.2,(code n).2.1) :=
  (show ∀ k : Fin 6, code (mirror k) =
    ((code k).1,(code k).2.2,(code k).2.1) by decide) n

theorem mirror_cell (n : Fin 6) (i j : Point) :
    member (mirror n) i j=member n j i := by
  simp only [member,mirror_code]
  ring

variable {A : Raw} {R S : Axis} {n : Fin 6}

theorem swapped (ok : scan A R S=some n) :
    scan (opposite A) S R=some (mirror n) := by
  obtain ⟨small,read⟩ := (scan_iff _ _ _ _).mp ok
  apply (scan_iff _ _ _ _).mpr
  refine ⟨fun i j => small j i,?_⟩
  intro i j
  rw [mirror_cell,← read j i]
  unfold corner digits opposite
  ring

end LegendrePairs.QuinticTranslation.DigitSix.Support
