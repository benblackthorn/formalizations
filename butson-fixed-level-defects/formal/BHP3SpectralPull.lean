module

public import BHP3SpectralBase
public import BHP3GaussTwist

public section

/- Pulling a character through a motion generally changes the phases at
the four block origins. Retain these entries in the change of basis. -/
namespace BHP3Rect.Spectrum
open Transport

variable {K : Type*} [CommRing K] {T : Site ≃ Site}

/-- Four-coordinate action of the site permutation with the induced phase at each origin. -/
def phaseChange (χ : Phase K) (T : Site ≃ Site) (ν : Plane) : Matrix Bits Bits K :=
  Matrix.of fun i j =>
    let a := T (site i 0)
    if bits a = j then χ.val (-pairing ν (coord a)) else 0

theorem phase_entry (χ : Phase K) (T : Site ≃ Site) (ν : Plane) (v : Bits → K) (i : Bits) :
    (phaseChange χ T ν).mulVec v i = expand χ ν v (T (site i 0)) := by
  change (∑ j : Bits, phaseChange χ T ν i j * v j) = _
  simp [phaseChange, ite_mul, expand]

private theorem decode (χ : Phase K) (ν : Plane) {v w : Bits → K}
    (he : expand χ ν v = expand χ ν w) : v = w := by
  funext i
  exact (origin χ ν v i).symm.trans ((congrFun he (site i 0)).trans (origin χ ν w i))

private theorem change_basis (χ : Phase K) (T : Site ≃ Site) (ν μ : Plane)
    (g : ∀ f, Active χ ν f → Active χ μ (pull T f)) (v : Bits → K) :
    expand χ μ ((phaseChange χ T ν).mulVec v) = pull T (expand χ ν v) := by
  obtain ⟨w,hw,_⟩ := (active_iff χ μ _).mp (g _ (active_expand χ ν v))
  have he : (phaseChange χ T ν).mulVec v = w := by
    funext i
    rw [phase_entry]
    exact (congrFun hw (site i 0)).symm.trans (origin χ μ w i)
  rw [he, hw]

theorem across {L : Plane ≃ Plane} {dual : Plane → Plane} {s : F}
    (g : Routes T L dual) (hs : Twists T s) (χ : Phase K) (b : K) (u : F) (ν : Plane) :
    (block χ b (s*u) (dual ν)).charpoly = (block χ b u ν).charpoly := by
  have hf := change_basis χ T ν (dual ν) (fun f => (g.active χ ν f).mpr)
  have hb : ∀ f, Active χ (dual ν) f → Active χ ν (pull T.symm f) := by
    intro f h
    apply (g.active χ ν _).mp
    rw [redo]
    exact h
  have hi := change_basis χ T.symm (dual ν) ν hb
  apply transported (E := phaseChange χ T ν) (D := phaseChange χ T.symm (dual ν)) rfl
  · apply by_action
    intro v
    apply decode χ (dual ν)
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, hf, hi, redo]
  · apply by_action
    intro v
    apply decode χ ν
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, hi, hf, undo]
  · apply by_action
    intro v
    apply decode χ (dual ν)
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← intertwine, hf, hf, ← intertwine, hs.letter]

end BHP3Rect.Spectrum
