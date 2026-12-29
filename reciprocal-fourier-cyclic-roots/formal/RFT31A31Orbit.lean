module

public import RFT31A31Lag

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

/-- Products of the four actual triples of powers of x, in the order
D,E,Q,F. The last equation needs x ≠ 1. -/
structure Traces (d e r f : ℂ) : Prop where
  de : d*e = 3+r+f
  rf : r*f = 3+d+e
  df : d*f = d+e+f
  er : e*r = d+e+r
  dr : d*r = d+r+f
  ef : e*f = e+r+f
  dd : d^2 = r+2*e
  ee : e^2 = f+2*d
  rr : r^2 = e+2*f
  ff : f^2 = d+2*r
  all : d+e+r+f = -1

theorem Traces.flip {d e r f : ℂ} (h : Traces d e r f) :
    Traces e d f r := by
  constructor
  · linear_combination h.de
  · linear_combination h.rf
  · linear_combination h.er
  · linear_combination h.df
  · linear_combination h.ef
  · linear_combination h.dr
  · exact h.ee
  · exact h.dd
  · exact h.ff
  · exact h.rr
  · linear_combination h.all

/-- Every displayed quotient is the sum of the wrapped monomials,
each divided by x¹³ before multiplying x¹³−1. -/
theorem traces_at {x : ℂ} (h : x^13 = 1) (ne : x ≠ 1) :
    Traces (dBlock x) (eBlock x) (qBlock x) (fBlock x) := by
  constructor <;> simp only [dBlock, eBlock, qBlock, fBlock]
  · linear_combination (3+x^2+x^6+x^8) * h
  · linear_combination (3+x+x^3+x^4) * h
  · linear_combination (x+x^3+x^4+x^7) * h
  · linear_combination (x+x^2+x^3+x^4+x^5) * h
  · linear_combination (x+x^2) * h
  · linear_combination (x^2+x^4+x^5+x^6+x^7+x^8+x^10) * h
  · linear_combination x^5 * h
  · linear_combination (2*x+2*x^3+x^7+2*x^9+x^11) * h
  · ring
  · linear_combination (x+2*x^2+2*x^5+x^3+2*x^6+x^9) * h
  · apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination h

/-- Conjugation of a power is its complementary power, not a
second choice of primitive root. -/
theorem star_pair {x : ℂ} {m i j : ℕ} (h : x^m = 1)
    (hm : m ≠ 0) (e : i+j=m) : star (x^i) = x^j := by
  have hu : ‖x‖ = 1 := Complex.norm_eq_one_of_pow_eq_one h hm
  have hn : x ≠ 0 := by
    intro hz
    simp [hz] at hu
  have hi : ‖x^i‖ = 1 := by rw [norm_pow, hu, one_pow]
  have he : star (x^i) = (x^i)⁻¹ := (Complex.inv_eq_conj hi).symm
  apply mul_left_cancel₀ (pow_ne_zero i hn)
  rw [he, mul_inv_cancel₀ (pow_ne_zero i hn), ← pow_add, e, h]

theorem star_traces {x : ℂ} (h : x^13 = 1) :
    star (dBlock x) = eBlock x ∧ star (eBlock x) = dBlock x ∧
    star (qBlock x) = fBlock x ∧ star (fBlock x) = qBlock x := by
  have rev (i j : ℕ) (he : i+j=13) := star_pair h (by decide) he
  have a : star x = x^12 := by simpa only [pow_one] using rev 1 12 rfl
  have d : star (dBlock x) = eBlock x := by
    simp only [dBlock, eBlock, star_add, a, rev 3 10 rfl, rev 9 4 rfl]
    ring
  have r : star (qBlock x) = fBlock x := by
    simp only [qBlock, fBlock, star_add, rev 2 11 rfl, rev 5 8 rfl, rev 6 7 rfl]
    ring
  refine ⟨d, ?_, r, ?_⟩
  · rw [← d, star_star]
  · rw [← r, star_star]

end RFT31.OriginalSix.Pilot
