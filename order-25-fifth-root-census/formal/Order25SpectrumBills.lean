module

public import Order25SpectrumUniform
import Order25LinesMoments
import Order25GapPairOrdinaryAngular

public section

/- The entire row-or-column subclass, with no rank or high-gap premise. The
   base-position swap is kept under genuine transpose. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity

open General (Rays advance endRay toll letter basic)
open General.UniformCase (pt bill leg diagonalized)
open LegendrePairs.Order25.Lines (five_sum)
open Spectral (Grid)

theorem at_plain (a p : Axis) (i : F) : advance basic (pt a p i) p = pt a p (i+1) := by
  have edge : General.startRay basic (pt a p i) (pt a p (i+1)) = p := by
    change (a.2+(i+1)*p.1-(a.2+i*p.1),a.1+(i+1)*p.2-(a.1+i*p.2)) = p
    apply Prod.ext <;> dsimp <;> ring
  have pick := General.next_start basic (pt a p i) (pt a p (i+1))
  rw [edge] at pick
  exact pick

theorem one_leg (a p : Axis) (i j : F) (same : i+1=j) :
    along basic (pt a p i,p) = (pt a p j,p) := by
  change (advance basic (pt a p i) p,endRay basic (pt a p i) (advance basic (pt a p i) p)) = _
  rw [at_plain,← same]
  apply Prod.ext
  · rfl
  · change (a.2+(i+1)*p.1-(a.2+i*p.1),a.1+(i+1)*p.2-(a.1+i*p.2)) = p
    apply Prod.ext <;> dsimp <;> ring

theorem no_charge {T : PhaseTable} (spec : (angular phase (letter basic T) 1).charpoly = fourier)
    (a p : Axis) : bill T a p=0 := by
  let r := fun i => (pt a p i,p)
  have read (i : F) : charge basic T (r i) = -leg T a p i := by
    change -(toll T (pt a p i) (advance basic (pt a p i) p)) = _
    rw [at_plain]; rfl
  have h := (lap (fifth_on_grid spec) (r 0) (r 1) (r 2) (r 3) (r 4) (r 0)
    (one_leg a p 0 1 (by decide)) (one_leg a p 1 2 (by decide))
    (one_leg a p 2 3 (by decide)) (one_leg a p 3 4 (by decide))
    (one_leg a p 4 0 (by decide))).2
  simp only [read] at h
  calc
    _ = -(-leg T a p 0 + -leg T a p 1 + -leg T a p 2 + -leg T a p 3 + -leg T a p 4) := by
      rw [bill,LegendrePairs.Order25.Lines.five_sum]; ring
    _ = 0 := by rw [h,neg_zero]

theorem entire {A : EMatrix} (hb : physicalB A) (arm : physicalR A ∨ physicalC A) :
    (angular phase A 1).charpoly = fourier ↔
      ∃ T : PhaseTable, Compare A (letter basic T) ∧ ∀ a p, bill T a p=0 := by
  constructor
  · intro h
    obtain ⟨T,d⟩ := whole_plain hb (arm.imp id (physical_column A).mp) h
    exact ⟨T,d,no_charge ((compare_angular d 1).symm.trans h)⟩
  · rintro ⟨T,d,h⟩
    exact (compare_angular d 1).trans
      ((diagonalized h).trans General.UniformCase.spectrum)

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity
end
