module

public import RFT31A31Real

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

variable {u v d e r f : ℂ}

theorem cross_constant (c : ColourPair u v) (h : Traces d e r f) :
    hh u r * g₀ v u e d r + hh v r * g₁ v u e d r =
      (1-v)*(d+e-(r+f)) := by
  have step₀ : hh u r * g₀ v u e d r + hh v r * g₁ v u e d r =
      (1-v)*(d-r+e*r-d*r) := by
    unfold g₀ g₁ hh
    linear_combination -(e*r)*c.uu + (e*r-d*r)*c.uv + r^2*c.vv
  rw [step₀]
  linear_combination (1-v)*h.er - (1-v)*h.dr

/-- Both w and its reciprocal have the same coefficient. -/
theorem cross_both (c : ColourPair u v) (h : Traces d e r f) :
    hh v r * g₀ v u e d r = -(1-v)*(r-f) ∧
    hh u r * g₁ v u e d r = -(1-v)*(r-f) := by
  constructor
  · unfold g₀ hh
    linear_combination -(e*r)*c.uv - d*r*c.vv - h.er - u*h.dr - v*h.rr -
      (d+e+r+f)*c.uv_sum
  · unfold g₁ hh
    linear_combination e*r*c.uu + r^2*c.uv + v*h.er + u*h.dr + h.rr +
      (d+e+r+f)*c.uv_sum

theorem read_cross (c : ColourPair u v) (h : Traces d e r f)
    {w s : ℂ} (hw : w*s=1) :
    (hh u r + w*hh v r) * (g₀ v u e d r + s*g₁ v u e d r) =
      u*(v-u)*((d+e-(r+f))-(r-f)*(w+s)) := by
  obtain ⟨p,m⟩ := cross_both c h
  rw [c.difference]
  linear_combination (hh v r * g₁ v u e d r)*hw + cross_constant c h + w*p + s*m

/-- Diagonal term of the family 31 product at the selected frequency. -/
@[expose] def diagonal31 (w : ℂ) : ℂ :=
  (dBlock (w^2) + eBlock (w^2) - 1) * (w - star w)

/-- Mixed frequency term in the family 31 product. -/
@[expose] def mixed31 (w : ℂ) : ℂ :=
  (dBlock (w^2) + eBlock (w^2) - (qBlock (w^2) + fBlock (w^2))) -
    (qBlock (w^2) - fBlock (w^2)) * (w + star w)

/-- No choice of sign of w has been made here. The actual product is
upper height times conjugate lower height. -/
theorem actual_products {q w : ℂ} (hq : IsPrimitiveRoot q 12)
    (hx : (w^2)^13 = 1) (hne : w^2 ≠ 1) :
    constantPart q w = 27 + skew31 q * diagonal31 w ∧
    crossPart q w = q^4 * skew31 q * mixed31 w := by
  have h := traces_at hx hne
  have hw : w * star w = 1 := by
    have ht : w^26 = 1 := (pow_mul w 2 13).trans hx
    have hs : star w = w^25 := by
      simpa only [pow_one] using star_pair (i:=1) (j:=25) ht (by decide) rfl
    rw [hs, ← pow_succ']
    exact ht
  obtain ⟨a,b,c,d⟩ := read_heights hq hx
  constructor
  · unfold constantPart skew31 diagonal31
    rw [c,d,a,b]
    linear_combination read_constant (colour_pair hq) h hw
  · unfold crossPart skew31 mixed31
    rw [c,b]
    exact read_cross (colour_pair hq) h hw

end RFT31.OriginalSix.Pilot
