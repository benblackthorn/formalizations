module

public import RFT31A34Four

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

theorem rotate34 {x : ℂ} (h : x^13=1) :
    dBlock (x^2) = qBlock x ∧ eBlock (x^2) = fBlock x ∧
    qBlock (x^2) = eBlock x ∧ fBlock (x^2) = dBlock x := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold dBlock qBlock
    linear_combination x^5*h
  · unfold eBlock fBlock
    linear_combination (x^7+x^11)*h
  · exact (times_square31 h).2.1
  · exact (times_square31 h).2.2

theorem phase_trace34 {x : ℂ} (h : x^13=1) (l : Bool) :
    phase34 x l + phase34 (x^2) l + phase34 (x^4) l + phase34 (x^8) l = 0 := by
  obtain ⟨a,b,c,d⟩ := rotate34 h
  obtain ⟨e,f,g,j⟩ := rotate34 (power13 h 2)
  obtain ⟨m,n,p,q⟩ := rotate34 (power13 (power13 h 2) 2)
  have h₄ : x^4=(x^2)^2 := pow_mul x 2 2
  have h₈ : x^8=(x^4)^2 := pow_mul x 4 2
  rw [h₈,h₄]
  simp only [phase34,m,n,p,q,e,f,g,j,a,b,c,d]
  cases l <;> simp [arm34] <;> ring

theorem slot_power34 (y : ℂ) (k : Label) (b : Bool) (i : ℕ) :
    slot34 (y^i) k b =
      phase34 ((y^(frequency.symm k).1.val)^i)
        (if b then !(frequency.symm k).2 else (frequency.symm k).2) := by
  simp only [slot34]
  rw [← pow_mul,Nat.mul_comm i (frequency.symm k).1.val,pow_mul]

theorem slope_trace34 {y : ℂ} (h : y^13=1) (S : Mask) (b : Bool) :
    slope34 y S b + slope34 (y^2) S b + slope34 (y^4) S b + slope34 (y^8) S b = 0 := by
  unfold slope34
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro k _
  rw [slot_power34 y k b 2,slot_power34 y k b 4,slot_power34 y k b 8]
  exact phase_trace34 (power13 h (frequency.symm k).1.val) _

theorem slope_cube34 {y : ℂ} (h : y^13=1) (S : Mask) (b : Bool) :
    slope34 (y^3) S b = slope34 y S b := by
  unfold slope34
  apply Finset.sum_congr rfl
  intro k _
  obtain ⟨d,e,r,f⟩ := cubic_blocks30 (power13 h (frequency.symm k).1.val)
  rw [slot_power34 y k b 3]
  simp only [slot34,phase34,d,e,r,f]

theorem phase_path34 {z w x t : ℂ} (h : Path31 z w x t) (l : Bool) :
    Path31 z w (phase34 x l) (phase34 t l) := by
  have d := (h.add (h.pow 3)).add (h.pow 9)
  have e := ((h.pow 4).add (h.pow 10)).add (h.pow 12)
  have r := ((h.pow 2).add (h.pow 5)).add (h.pow 6)
  have f := ((h.pow 7).add (h.pow 8)).add (h.pow 11)
  have a : Path31 z w 3 3 := by
    have n := Path31.int (z:=z) (w:=w) 3
    norm_num at n
    exact n
  cases l
  · exact ((d.add e).add r).sub (a.mul f)
  · exact (((a.mul r).sub d).sub e).sub f

theorem slope_path34 {z w y t : ℂ} (h : Path31 z w y t) (S : Mask) (b : Bool) :
    Path31 z w (slope34 y S b) (slope34 t S b) := by
  unfold slope34
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa only [Int.cast_zero] using Path31.int (z:=z) (w:=w) 0
  | @insert k S hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact (phase_path34 (h.pow (frequency.symm k).1.val)
      (if b then !(frequency.symm k).2 else (frequency.symm k).2)).add ih

/-- Family 34 slope multiplied by the difference of the two colour powers. -/
@[expose] def coefficient34 (u : ℂ) (S : Mask) (b : Bool) (y : ℂ) : ℂ :=
  (u^2-u)*slope34 y S b

/-- Multiplication by the fixed cubic skew is inside each of the two
coefficients, with no assumption that this factor is rational. -/
theorem trace_data34 (u : ℂ) {y : ℂ} (h : y^13=1) (S : Mask) (b : Bool) :
    TraceData34 u y (coefficient34 u S b) := by
  constructor
  · intro z w x hu hy
    exact ((hu.pow 2).sub hu).mul (slope_path34 hy S b)
  · unfold coefficient34
    rw [slope_cube34 h]
  · unfold coefficient34
    rw [show y^9=(y^3)^3 from pow_mul y 3 3, slope_cube34 (power13 h 3), slope_cube34 h]
  · unfold coefficient34
    linear_combination (u^2-u)*slope_trace34 h S b

end RFT31.OriginalSix.Pilot
