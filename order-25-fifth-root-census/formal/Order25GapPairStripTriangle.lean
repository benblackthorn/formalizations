module

public import Order25GapPairStripSlope

public section

/- Every step uses the original angular sign and a single positive
   embedding. Ordinary keys 1,2,3 and 1,2,4 are centered coordinates. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.Strips

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open LegendrePairs.Order25.Lines (tone tone_add tone_inj tone_zero)

/-- The mixed phase difference along the line with the step factor t−v removed. -/
@[expose]
def toll (z : Params) (a c v t : F) : F :=
  let b₂ := 2*a*c+c^2*(t+v)
  let b₃ := 3*a^2*c+3*a*c^2*(t+v)+c^3*(t^2+t*v+v^2)
  z.1*b₂*(t^2-v^2) + z.2.1*b₂*(t^3-v^3) + z.2.2*b₃*(t^2-v^2)

theorem cross_slot (d : Sheet) (u v r t : F) :
    cross d (slot u v) (slot r t) = (d r t-d u t)-(d r v-d u v) := by
  simp only [cross,slot,place,add_sub_cancel_right]

theorem read_toll (z : Params) (a c v t : F) :
    cross (small z) (line a c v) (line a c t) = (t-v)*toll z a c v t := by
  unfold line
  rw [cross_slot]
  simp only [small,toll]
  ring

theorem read_triangle (z : Params) (a c v t j : F) :
    toll z a c v t + toll z a c t j + toll z a c j v =
      c^2*((t-v)*(j-t)*(j-v)) * (z.1+3*a*z.2.2+(z.2.1+c*z.2.2)*(v+t+j)) := by
  simp only [toll]
  ring

variable {z : Params} {x : Modes} (all : Common (small z) x) {p : F} (hp : p ≠ 0)
include all hp

theorem line_read (a c v t : F) (hv : v ≠ 0) (ht : t ≠ 0) :
    x (line a c v) (p,p*c) =
      tone (-(p*toll z a c v t)) * x (line a c t) (p,p*c) := by
  by_cases same : t=v
  · subst t
    have self : toll z a c v v=0 := by simp [toll]
    rw [self,mul_zero,neg_zero,tone_zero,one_mul]
  have ne := sub_ne_zero.mpr same
  let w := p/(t-v)
  have hw : w ≠ 0 := div_ne_zero hp ne
  have step : w*(t-v)=p := div_mul_cancel₀ _ ne
  have base : t+4-(v+4)=t-v := by ring
  have gap : a+t*c+1-(a+v*c+1)=(t-v)*c := by ring
  have f : outFreq w (line a c v) (line a c t)=(p,p*c) := by
    simp only [line,slot,outFreq,ordinary_port (a+t*c) v hv,ordinary_port (a+v*c) v hv,
      base,gap,← mul_assoc,step]
  have g : inFreq w (line a c v) (line a c t)=(p,p*c) := by
    simp only [line,slot,inFreq,ordinary_port (a+t*c) t ht,ordinary_port (a+v*c) t ht,
      base,gap,← mul_assoc,step]
  have leg := all w hw (line a c v) (line a c t)
  rw [f,g,read_toll,← mul_assoc,step] at leg
  exact leg

theorem triangle_zero (a c j : F) (hc : c ≠ 0)
    (hj : j ≠ 0) (hj₁ : j ≠ 1) (hj₂ : j ≠ 2)
    (hn : x (line a c 1) (p,p*c) ≠ 0) :
    z.1+3*a*z.2.2+(z.2.1+c*z.2.2)*(1+2+j) = 0 := by
  have l₀ := line_read all hp a c 1 2 one_ne_zero (by decide)
  have l₁ := line_read all hp a c 2 j (by decide) hj
  have l₂ := line_read all hp a c j 1 hj one_ne_zero
  let D := ((2:F)-1)*(j-2)*(j-1)
  let T := z.1+3*a*z.2.2+(z.2.1+c*z.2.2)*(1+2+j)
  have sum : -(p*toll z a c 1 2) + -(p*toll z a c 2 j) + -(p*toll z a c j 1) =
      -(p*(c^2*D))*T := by
    calc
      _ = -(p*(toll z a c 1 2+toll z a c 2 j+toll z a c j 1)) := by ring
      _ = _ := by rw [read_triangle]; unfold D T; ring
  have loop : x (line a c 1) (p,p*c) =
      tone (-(p*(c^2*D))*T) * x (line a c 1) (p,p*c) := by
    calc
      _ = tone (-(p*toll z a c 1 2))*x (line a c 2) (p,p*c) := l₀
      _ = _ := by
        rw [l₁,l₂,← mul_assoc,← mul_assoc,← tone_add,← tone_add,sum]
  have zero : tone (-(p*(c^2*D))*T) = tone 0 := by
    apply mul_right_cancel₀ hn
    exact loop.symm.trans (by rw [tone_zero,one_mul])
  have nz : D ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by decide) (sub_ne_zero.mpr hj₂)) (sub_ne_zero.mpr hj₁)
  exact (mul_eq_zero.mp (tone_inj zero)).resolve_left
    (neg_ne_zero.mpr (mul_ne_zero hp (mul_ne_zero (pow_ne_zero 2 hc) nz)))

theorem two_tests (a c v : F) (hc : c ≠ 0) (hv : v ≠ 0)
    (hn : x (line a c v) (p,p*c) ≠ 0) :
    z.1+3*a*z.2.2=0 ∧ z.2.1+c*z.2.2=0 := by
  have start : x (line a c 1) (p,p*c) ≠ 0 := by
    intro h
    exact hn ((line_read all hp a c v 1 hv one_ne_zero).trans (by rw [h,mul_zero]))
  have t₃ := triangle_zero all hp a c 3 hc (by decide) (by decide) (by decide) start
  have t₄ := triangle_zero all hp a c 4 hc (by decide) (by decide) (by decide) start
  have elim : ∀ b d : F, b+d*(1+2+3)=0 → b+d*(1+2+4)=0 → b=0 ∧ d=0 := by decide
  exact elim _ _ t₃ t₄

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.Strips
end
