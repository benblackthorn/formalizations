module

public import RFT41C14FiveShell

public section

/- Reverse direction via integer signed exponent identities, for an arbitrary function on the
seven residue classes. No characteristic-seven reduction of the complex coefficients. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Five
open RF.T41.Fourteen.Newton

variable {i j k m h u v : I}

private def packet (L : I → ℂ) (t : I) :=
  (L (2+t)-L (-2+t)) + (L (-3+2*t)-L (3+2*t)) +
  (L (1+4*t)-L (-1+4*t))

private theorem packet_cancel (L : I → ℂ) {t : I} (ht : t=3 ∨ t= -3) :
    packet L 0 + packet L t=0 := by
  have z : packet L 0=(L 2-L (-2))+(L (-3)-L 3)+(L 1-L (-1)) := by
    simp only [packet,mul_zero,add_zero]
  rw [z]
  rcases ht with ht|ht
  · rw [ht,packet,show (2:I)+3= -2 by decide,show (-2:I)+3=1 by decide,
      show (-3:I)+2*3=3 by decide,show (3:I)+2*3=2 by decide,
      show (1:I)+4*3= -1 by decide,show (-1:I)+4*3= -3 by decide]
    ring
  · rw [ht,packet,show (2:I)+(-3)= -1 by decide,show (-2:I)+(-3)=2 by decide,
      show (-3:I)+2*(-3)= -2 by decide,show (3:I)+2*(-3)= -3 by decide,
      show (1:I)+4*(-3)=3 by decide,show (-1:I)+4*(-3)=1 by decide]
    ring

private theorem alt_packet (L : I → ℂ) (m h t i : I) :
    alt L (m-h) (m+h) (m+h*t) i (2*i) (4*i) =
      packet (fun r => L (7*m*i+r*(h*i))) t := by
  unfold alt packet
  rw [show (m-h)*(2*i)+(m+h)*(4*i)+(m+h*t)*i=7*m*i+(2+t)*(h*i) by ring,
      show (m-h)*(4*i)+(m+h)*(2*i)+(m+h*t)*i=7*m*i+(-2+t)*(h*i) by ring,
      show (m-h)*(4*i)+(m+h)*i+(m+h*t)*(2*i)=7*m*i+(-3+2*t)*(h*i) by ring,
      show (m-h)*i+(m+h)*(4*i)+(m+h*t)*(2*i)=7*m*i+(3+2*t)*(h*i) by ring,
      show (m-h)*i+(m+h)*(2*i)+(m+h*t)*(4*i)=7*m*i+(1+4*t)*(h*i) by ring,
      show (m-h)*(2*i)+(m+h)*i+(m+h*t)*(4*i)=7*m*i+(-1+4*t)*(h*i) by ring]

private theorem reverse_alt (L : I → ℂ) (a b x i j k : I) :
    alt L a b x i k j= -alt L a b x i j k := by unfold alt; ring

/-- The omitted triple is unordered, so both orderings are required.
This implication is proved without taking moments. -/
theorem shell_sufficient (L : I → ℂ) (m h : I)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) (i0 : i≠0) (j0 : j≠0) (k0 : k≠0)
    (sum : i+j+k=0) (o : Offset u v) :
    alt L (m-h) (m+h) (m+h*u) i j k +
    alt L (m-h) (m+h) (m+h*v) i j k=0 := by
  have van : alt L (m-h) (m+h) (m+h*u) i (2*i) (4*i) +
      alt L (m-h) (m+h) (m+h*v) i (2*i) (4*i)=0 := by
    rw [alt_packet,alt_packet]
    rcases o with ⟨a,b⟩|⟨a,b⟩
    · rw [a]
      exact packet_cancel _ b
    · rw [a,add_comm]
      exact packet_cancel _ b
  rcases triple_ratio ij ik jk i0 j0 k0 sum with ⟨r,s⟩|⟨r,s⟩
  · rw [r,s]
    exact van
  · rw [r,s,reverse_alt L _ _ (m+h*u) i (2*i) (4*i),
      reverse_alt L _ _ (m+h*v) i (2*i) (4*i)]
    linear_combination -van

end RF.T41.Fourteen.Rows.Five
