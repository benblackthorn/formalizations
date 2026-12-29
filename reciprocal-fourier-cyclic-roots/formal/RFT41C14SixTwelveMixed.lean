module

public import RFT41C14SixTwelveWord

public section

/- Write the six ordered alternating slots as the difference of two mixed differences with equal
area. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Fourteen.Newton

/-- Mixed second difference with two prescribed steps. -/
def mixed12 (f : I → I) (t z w : I) :=
  f (t+z+w)-f (t+z)-f (t+w)+f t

/-- Base exponent in the alternating expansion for the three omitted frequencies. -/
def base12 (a b x i j k : I) := a*(j+k-i)+(b+x)*i
theorem alt_mixed (f : I → I) (a b x i j k : I) :
    alt12 f a b x i j k =
    mixed12 f (base12 a b x i j k) ((b-a)*(j-i)) ((x-a)*(k-i)) -
    mixed12 f (base12 a b x i j k) ((b-a)*(k-i)) ((x-a)*(j-i)) := by
  let t := base12 a b x i j k
  have e1 : a*j+b*k+x*i=t+(b-a)*(k-i) := by unfold t base12; ring
  have e2 : a*k+b*j+x*i=t+(b-a)*(j-i) := by unfold t base12; ring
  have e3 : a*k+b*i+x*j=t+(x-a)*(j-i) := by unfold t base12; ring
  have e4 : a*i+b*k+x*j=t+(b-a)*(k-i)+(x-a)*(j-i) := by unfold t base12; ring
  have e5 : a*i+b*j+x*k=t+(b-a)*(j-i)+(x-a)*(k-i) := by unfold t base12; ring
  have e6 : a*j+b*i+x*k=t+(x-a)*(k-i) := by unfold t base12; ring
  rw [alt12,e1,e2,e3,e4,e5,e6,mixed12,mixed12]
  unfold t
  ring

theorem mix_four (u t z w : I) :
    mixed12 (shiftPower 4 u) t z w = 24*u*z*w*(2*t+z+w) := by
  unfold mixed12 shiftPower
  ring

theorem mix_five (u t z w : I) :
    mixed12 (shiftPower 5 u) t z w =
    20*u*z*w*(6*t^2+6*t*(z+w)+2*(z+w)^2-z*w+2*u^2) := by
  unfold mixed12 shiftPower
  ring

theorem rectangular_five (u t z w r s : I) :
    mixed12 (shiftPower 5 u) t (z*r) (w*s) -
    mixed12 (shiftPower 5 u) t (z*s) (w*r) =
    40*u*(z*w*(w-z))*(r*s*(s-r))*(3*t+(z+w)*(r+s)) := by
  rw [mix_five,mix_five]
  ring

theorem rectangular_four (u t z w r s : I) :
    mixed12 (shiftPower 4 u) t (z*r) (w*s) -
    mixed12 (shiftPower 4 u) t (z*s) (w*r) =
    24*u*(z*w*(w-z))*(r*s*(s-r)) := by
  rw [mix_four,mix_four]
  ring

theorem alt_four (u a b x i j k : I) :
    alt12 (shiftPower 4 u) a b x i j k =
      24*u*Five.vand a b x*Five.vand i j k := by
  rw [alt_mixed,rectangular_four,show (x-a)-(b-a)=x-b by ring,
    show (k-i)-(j-i)=k-j by ring,Five.vand,Five.vand]

theorem alt_five (u a b x i j k : I) :
    alt12 (shiftPower 5 u) a b x i j k =
      40*u*Five.vand a b x*Five.vand i j k*((a+b+x)*(i+j+k)) := by
  have translate : 3*base12 a b x i j k+(b-a+(x-a))*(j-i+(k-i)) =
      (a+b+x)*(i+j+k) := by unfold base12; ring
  rw [alt_mixed,rectangular_five,translate,show (x-a)-(b-a)=x-b by ring,
    show (k-i)-(j-i)=k-j by ring,Five.vand,Five.vand]

end RF.T41.Fourteen.Rows.Six
