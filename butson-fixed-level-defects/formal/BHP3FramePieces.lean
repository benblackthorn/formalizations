module

public import BHP3FrameZero

public section

/- There is one retained coordinate at character zero. Each of the
sixteen generic characters carries three, each of the eight special
characters carries four. No coordinate belongs to two tags. -/
namespace BHP3Rect.Paired
open Gauss Spectrum Transport

/-- Scalar coordinate for a special frequency, set to zero at a generic frequency. -/
@[expose] noncomputable def lineAt (x : Vec) : Wave → ℂ
  | (_,.inl _) => 0
  | (k,.inr i) => x (.inl (.inr (k,i)))

/-- Three coordinates belonging to the chosen nonzero frequency. -/
@[expose] noncomputable def colAt (x : Vec) (w : Wave) (i : Fin 3) : ℂ := x (.inr (w,i))

/-- Assemble the scalar coordinate and triple for one local expansion. -/
@[expose] noncomputable def cellAt (x : Vec) (w : Wave) : Cell → ℂ
  | .inl _ => lineAt x w
  | .inr i => colAt x w i

/-- Physical contribution of one frequency, transported from its representative. -/
@[expose] noncomputable def piece (χ : Phase ℂ) : Tag → Vec → Tape ℂ
  | .inl _,x => zeroSeed χ (x (.inl (.inl ())))
  | .inr w,x => pull (travel w) (localSeed χ (kind w.2) (cellAt x w))

theorem piece_fiber {χ : Phase ℂ} (hn : χ.val 1 ≠ 1) (t : Tag) (x : Vec) :
    Fiber χ (address t) (piece χ t x) := by
  rcases t with (a|w)
  · exact zero_fiber χ _
  · apply (travel_fiber χ w _).mpr
    apply seed_fiber hn
    rcases w with ⟨k,i|j⟩
    · intro _
      rfl
    · intro h
      exact ((by decide : true ≠ false) h).elim

theorem pieces_inj (χ : Phase ℂ) {b : ℂ} (hb : 10*b = 1) {x y : Vec}
    (he : ∀ t, piece χ t x = piece χ t y) : x = y := by
  have k (w : Wave) : cellAt x w = cellAt y w := by
    apply seed_injective χ (kind w.2) hb
    have e := he (.inr w)
    rw [piece, piece] at e
    exact (undo (travel w) _).symm.trans
      ((congrArg (pull (travel w).symm) e).trans (undo (travel w) _))
  funext i
  rcases i with ((a|⟨m,j⟩)|⟨w,j⟩)
  · cases a
    exact zero_injective χ (he (.inl ()))
  · exact congrFun (k (m,.inr j)) (.inl ())
  · exact congrFun (k w) (.inr j)

theorem key_card : Fintype.card Key = 81 := by decide

end BHP3Rect.Paired
