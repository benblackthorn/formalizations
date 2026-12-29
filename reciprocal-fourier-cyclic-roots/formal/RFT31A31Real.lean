module

public import RFT31A31Phase

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

variable {u v d e r f : ℂ}

/-- Coefficient of w⁰ in the sum of the two height norms. -/
theorem height_constant (c : ColourPair u v) (h : Traces d e r f) :
    g₀ u v d e f * g₀ v u e d r + g₁ u v d e f * g₁ v u e d r +
      (hh u r * hh v f + hh v r * hh u f) = 27 := by
  have lower : g₀ u v d e f * g₀ v u e d r + g₁ u v d e f * g₁ v u e d r =
      4*d*e+2*r*f-(d^2+e^2+d*r+e*f+e*r+d*f) := by
    unfold g₀ g₁
    linear_combination (3*d*e+r*f)*c.uv + (d^2+d*r)*c.vv +
      (e^2+e*f)*c.uu + (d^2+d*r+e^2+e*f+e*r+d*f)*c.uv_sum
  have upper : hh u r * hh v f + hh v r * hh u f = 2-r-f+2*r*f := by
    unfold hh
    linear_combination (r+f)*c.uv_sum + (2*r*f)*c.uv
  rw [lower, upper]
  linear_combination 4*h.de + 4*h.rf - h.dd - h.ee - h.dr - h.ef -
    h.er - h.df - h.all

/-- Coefficient of w. Flipping both pairs gives the inverse coefficient. -/
theorem height_linear (c : ColourPair u v) (h : Traces d e r f) :
    g₁ u v d e f * g₀ v u e d r + hh v r * hh v f =
      (v-u)*(d+e-1) := by
  have lowStep : g₁ u v d e f * g₀ v u e d r + hh v r * hh v f =
      1+v*(r+f)+u*d*e-u*(d^2+e^2)-v*(d*r+e*f)-(e*r+d*f) := by
    unfold g₀ g₁ hh
    linear_combination -(d*e+d*f)*c.uv - d*e*c.uv_sum +
      (r*f-d^2)*c.vv - e*f*c.uu
  rw [lowStep]
  linear_combination u*h.de - u*h.dd - u*h.ee - v*h.dr - v*h.ef -
    h.er - h.df + (2-d-e)*c.uv_sum - (v+1)*h.all

theorem read_constant (c : ColourPair u v) (h : Traces d e r f)
    {w s : ℂ} (hw : w*s=1) :
    (g₀ u v d e f + w*g₁ u v d e f) * (g₀ v u e d r + s*g₁ v u e d r) +
    (hh u r + w*hh v r) * (hh v f + s*hh u f) =
      27 + (v-u)*(d+e-1)*(w-s) := by
  linear_combination (g₁ u v d e f * g₁ v u e d r + hh v r * hh u f) * hw +
    height_constant c h + w * height_linear c h + s * height_linear c.flip h.flip

end RFT31.OriginalSix.Pilot
