module

public import RFT31A30Labels
public import RFT31A31Common

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

/-- A single substitution acts on both signs without changing S. -/
theorem slot_path30 {z w y t : ℂ} (h : Path31 z w y t)
    (p : CyclotomicBank.Slot × Bool) :
    Path31 z w (slot30 y p) (slot30 t p) := by
  let x := h.pow p.1.val
  have d := (x.add (x.pow 3)).add (x.pow 9)
  have e := ((x.pow 4).add (x.pow 10)).add (x.pow 12)
  have r := ((x.pow 2).add (x.pow 5)).add (x.pow 6)
  have f := ((x.pow 7).add (x.pow 8)).add (x.pow 11)
  have a : Path31 z w 3 3 := by
    have n := Path31.int (z:=z) (w:=w) 3
    norm_num at n
    exact n
  have b := a.mul (((d.sub e).add r).sub f)
  simp only [slot30]
  split
  · exact b.neg
  · exact b

theorem slope_path30 {z w y t : ℂ} (h : Path31 z w y t) (S : Mask) :
    Path31 z w (slope30 y S) (slope30 t S) := by
  unfold slope30
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa only [Int.cast_zero] using Path31.int (z:=z) (w:=w) 0
  | @insert k S hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact (slot_path30 h (frequency.symm k)).add ih

/-- Each of the four actual triples is invariant, not merely their
unordered family: 1→3→9, 4→12→10, 2→6→5 and 7→8→11. -/
theorem cubic_blocks30 {x : ℂ} (h : x^13=1) :
    dBlock (x^3) = dBlock x ∧ eBlock (x^3) = eBlock x ∧
    qBlock (x^3) = qBlock x ∧ fBlock (x^3) = fBlock x := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold dBlock
    linear_combination (x^14+x)*h
  · unfold eBlock
    linear_combination (x^17+x^4+x^23+x^10)*h
  · unfold qBlock
    linear_combination (x^2+x^5)*h
  · unfold fBlock
    linear_combination (x^8+x^11+x^20+x^7)*h

theorem cubic_slope30 {y : ℂ} (hy : y^13=1) (S : Mask) :
    slope30 (y^3) S = slope30 y S := by
  unfold slope30
  apply Finset.sum_congr rfl
  intro k _
  let i := (frequency.symm k).1.val
  have hx : (y^i)^13=1 := by
    rw [← pow_mul, Nat.mul_comm i 13, pow_mul, hy, one_pow]
  have hw : (y^3)^i = (y^i)^3 := by
    rw [← pow_mul, Nat.mul_comm 3 i, pow_mul]
  obtain ⟨d,e,r,f⟩ := cubic_blocks30 hx
  simp only [slot30]
  rw [hw, d, e, r, f]

end RFT31.OriginalSix.Pilot
