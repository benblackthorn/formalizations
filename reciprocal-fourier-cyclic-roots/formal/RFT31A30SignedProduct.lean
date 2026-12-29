module

public import RFT31A30Antipodes

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

/-- Cross term in positive-slot order. -/
@[expose] def pulse30 (d e r f : ℂ) : ℂ := 3*(d-e+r-f)

/-- First factored expression for the signed product of family 30. -/
@[expose] def bright30 (v d e r f : ℂ) : ℂ :=
  ((2-r)+v*(2*d-e-f))*((2-f)+v⁻¹*(2*e-d-r))

/-- Second factored expression for the signed product of family 30. -/
@[expose] def dark30 (v d e r f : ℂ) : ℂ :=
  3*((r+v*(e-f))*(f+v⁻¹*(d-r)))

variable {v d e r f : ℂ}

theorem bright_cross30 (h : Traces d e r f) :
    (2*d-e-f)*(2-f) = pulse30 d e r f := by
  unfold pulse30
  linear_combination -2*h.df + h.ef + h.ff

theorem dark_cross30 (h : Traces d e r f) :
    3*(e-f)*f = -pulse30 d e r f := by
  unfold pulse30
  linear_combination 3*h.ef - 3*h.ff

theorem products30 (h : Traces d e r f) (nv : v ≠ 0) :
    bright30 v d e r f = 27+(v-v⁻¹)*pulse30 d e r f ∧
    dark30 v d e r f = 27-(v-v⁻¹)*pulse30 d e r f := by
  have a : (2-r)*(2-f)+(2*d-e-f)*(2*e-d-r) = 27 := by
    linear_combination 5*h.de + 2*h.rf - 2*h.dd - 2*h.ee - 2*h.dr -
      2*h.ef + h.er + h.df - 2*h.all
  have b : 3*(r*f+(e-f)*(d-r)) = 27 := by
    linear_combination 6*h.rf + 3*h.de - 3*h.er - 3*h.df
  have t : pulse30 e d f r = -pulse30 d e r f := by unfold pulse30; ring
  constructor
  · unfold bright30
    linear_combination a + v*bright_cross30 h + v⁻¹*bright_cross30 h.flip +
      v⁻¹*t + ((2*d-e-f)*(2*e-d-r))*mul_inv_cancel₀ nv
  · unfold dark30
    linear_combination b + v*dark_cross30 h + v⁻¹*dark_cross30 h.flip -
      v⁻¹*t + (3*(e-f)*(d-r))*mul_inv_cancel₀ nv

theorem inverse_traces {x : ℂ} (hx : x^13=1) :
    dBlock x⁻¹ = eBlock x ∧ eBlock x⁻¹ = dBlock x ∧
    qBlock x⁻¹ = fBlock x ∧ fBlock x⁻¹ = qBlock x := by
  have hn : ‖x‖=1 := Complex.norm_eq_one_of_pow_eq_one hx (by decide)
  have h := star_traces hx
  change starRingEnd ℂ (dBlock x) = eBlock x ∧
    starRingEnd ℂ (eBlock x) = dBlock x ∧ starRingEnd ℂ (qBlock x) = fBlock x ∧
    starRingEnd ℂ (fBlock x) = qBlock x at h
  rw [Complex.inv_eq_conj hn]
  simpa only [qBlock, fBlock, dBlock, eBlock, map_add, map_pow] using h

/-- In each product the second colour and parameter are inverses.
No norm condition on z is used. -/
theorem waves30 {q x : ℂ} (hq : IsPrimitiveRoot q 12)
    (hx : x^13=1) (z : ℂ) :
    let v := q^3*z
    let d := dBlock x
    let e := eBlock x
    let r := qBlock x
    let f := fBlock x
    wave p30A q z x * wave p30A q⁻¹ z⁻¹ x⁻¹ = bright30 v d e r f ∧
    wave p30A q z (-x) * wave p30A q⁻¹ z⁻¹ (-x)⁻¹ = dark30 v d e r f := by
  have hp := colour_pair hq
  have hn : ‖q‖=1 := Complex.norm_eq_one_of_pow_eq_one hq.pow_eq_one (by decide)
  have hi : (q⁻¹)^4+(q⁻¹)^8 = -1 := by
    rw [Complex.inv_eq_conj hn, ← map_pow, ← map_pow, ← map_add, hp.uv_sum,
      map_neg, map_one]
  have hd : skew31 q⁻¹ = -skew31 q := by
    rw [Complex.inv_eq_conj hn]
    calc
      _ = starRingEnd ℂ (skew31 q) := by simp only [skew31,map_sub,map_pow]
      _ = _ := star_skew31 hq
  have hk : x^3*(x⁻¹)^3 = 1 := by
    have h₀ : x ≠ 0 := by intro h; rw [h] at hx; norm_num at hx
    rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero 3 h₀)]
  have hl : (q⁻¹)^3*z⁻¹ = (q^3*z)⁻¹ := by rw [inv_pow, mul_inv_rev, mul_comm]
  obtain ⟨a,b⟩ := antipodes30 hp.uv_sum hx z
  obtain ⟨c,g⟩ := antipodes30 hi (show (x⁻¹)^13 = 1 by rw [inv_pow,hx,inv_one]) z⁻¹
  obtain ⟨d,e,r,f⟩ := inverse_traces hx
  have hk' : (x^3*skew31 q)*((x⁻¹)^3*skew31 q⁻¹) = 3 := by
    rw [hd]
    have hsq : (skew31 q)^2 = -3 := hp.square
    linear_combination -(skew31 q)^2*hk - hsq
  dsimp only
  constructor
  · unfold bright30
    rw [a,c,d,e,r,f,hl, mul_mul_mul_comm, hk, one_mul]
  · unfold dark30
    rw [inv_neg,b,g,e,r,f,hl, mul_mul_mul_comm, hk']

end RFT31.OriginalSix.Pilot
