module

public import RFT31A34Antipodes

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

/-- Unreplaced homogeneous version: even when x=1 these two values
are zero. For x≠1 they become −1−4F and 1+4Q. -/
@[expose] def arm34 (d e r f : ℂ) (l : Bool) : ℂ :=
  if l then 3*r-d-e-f else d+e+r-3*f

/-- First factored product for the family 34 expansion. -/
@[expose] def light34 (D t d e r f : ℂ) : ℂ :=
  ((2-r)+t*D*(e-f))*((2-f)-t⁻¹*D*(d-r))

/-- Second factored product for the family 34 expansion. -/
@[expose] def shade34 (D t d e r f : ℂ) : ℂ :=
  (-D*r+t*(-2*d+e+f))*(D*f+t⁻¹*(-2*e+d+r))

variable {D t d e r f : ℂ}

theorem cross34 (h : Traces d e r f) :
    (e-f)*(2-f) = d+e+r-3*f ∧
    (-2*d+e+f)*f = 3*r-d-e-f := by
  constructor
  · linear_combination -h.ef+h.ff
  · linear_combination -2*h.df+h.ef+h.ff

/-- Slot order switches on t⁻¹; the factor D came from the static
wave on the odd bit and from the dynamic wave on the even bit. -/
theorem signed34 (h : Traces d e r f) (hd : D^2= -3) (nt : t ≠ 0) :
    light34 D t d e r f =
      27 + D*(t*arm34 d e r f false + t⁻¹*arm34 d e r f true) ∧
    shade34 D t d e r f =
      27 + D*(t*arm34 d e r f true + t⁻¹*arm34 d e r f false) := by
  have a : (2-r)*(2-f)+3*(e-f)*(d-r)=27 := by
    linear_combination 4*h.rf+3*h.de-3*h.er-3*h.df-2*h.all
  have b : 3*r*f+(-2*d+e+f)*(-2*e+d+r)=27 := by
    linear_combination 4*h.rf+5*h.de-2*h.dd-2*h.ee-2*h.dr-2*h.ef+h.er+h.df
  obtain ⟨p,m⟩ := cross34 h
  obtain ⟨q,n⟩ := cross34 h.flip
  have i := mul_inv_cancel₀ nt
  constructor
  · change light34 D t d e r f =
      27 + D*(t*(d+e+r-3*f) + t⁻¹*(3*r-d-e-f))
    unfold light34
    linear_combination a + D*t*p - D*t⁻¹*q -
      (e-f)*(d-r)*hd - D^2*(e-f)*(d-r)*i
  · change shade34 D t d e r f =
      27 + D*(t*(3*r-d-e-f) + t⁻¹*(d+e+r-3*f))
    unfold shade34
    linear_combination b + D*t*m - D*t⁻¹*n -
      r*f*hd + (-2*d+e+f)*(-2*e+d+r)*i

theorem product_pair34 {q x : ℂ} (hq : IsPrimitiveRoot q 12)
    (hx : x^13=1) (z : ℂ) :
    let t := q^3*z⁻¹
    let D := skew31 q
    let d := dBlock x
    let e := eBlock x
    let r := qBlock x
    let f := fBlock x
    wave p34A q z x * wave p34A q⁻¹ z⁻¹ x⁻¹ = light34 D t d e r f ∧
    wave p34A q z (-x) * wave p34A q⁻¹ z⁻¹ (-x)⁻¹ = shade34 D t d e r f := by
  have hD : skew31 q⁻¹ = -skew31 q := by
    rw [Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hq.pow_eq_one (by decide))]
    calc
      _ = starRingEnd ℂ (skew31 q) := by simp only [skew31,map_sub,map_pow]
      _ = _ := star_skew31 hq
  have ht : (q⁻¹)^3*(z⁻¹)⁻¹ = (q^3*z⁻¹)⁻¹ := by rw [inv_pow,mul_inv_rev,mul_comm]
  obtain ⟨a,b⟩ := antipodes34 hq hx z
  obtain ⟨c,g⟩ := antipodes34 (inverse_twelve30 hq)
    (show (x⁻¹)^13=1 by rw [inv_pow,hx,inv_one]) z⁻¹
  obtain ⟨bd,be,br,bf⟩ := inverse_traces hx
  dsimp only
  constructor
  · rw [a,c,br,be,bf,ht,hD,light34]
    ring
  · rw [inv_neg,b,g,br,bd,be,bf,ht,hD,shade34]
    ring

end RFT31.OriginalSix.Pilot
