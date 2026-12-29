module

public import RFT41C14SixTwelveSkew

public section

/- Exact wave cancellation before taking any characteristic reduction. Use the same primitive
wave for both strict terms. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Fourteen.Newton RF.T41.Fourteen.Rows.Four

variable {ψ : ℂ} {x y a b : I}

theorem odd_flip12 (ψ : ℂ) (u : I) : oddWave ψ (-u)= -oddWave ψ u := by
  simp only [oddWave,neg_neg]
  ring

theorem pair_flip12 (ψ : ℂ) (u : I) : pairWave ψ (-u)=pairWave ψ u := by
  simp only [pairWave,neg_neg]
  ring

theorem odd_mul12 (hp : IsPrimitiveRoot ψ 7) (u v : I) :
    oddWave ψ u * oddWave ψ v = pairWave ψ (u+v) - pairWave ψ (u-v) := by
  unfold oddWave pairWave
  rw [show -(u+v)= -u + -v by ring,show -(u-v)= -u+v by ring,
    show u-v=u+ -v by ring]
  simp only [join hp]
  ring

theorem explicit12 (ψ : ℂ) (a b x l d : I) :
    response12 ψ a b x 0 l (-l) d =
      oddWave ψ (d*x) * (oddWave ψ (l*(a-b)) + oddWave ψ (l*(x-a)) +
        oddWave ψ (l*(b-x))) := by
  simp only [response12,alt_sym12,oddWave]

theorem opposite_cancel12 (ψ : ℂ) (l d : I) (holes : a+b=0) (pair : x+y=0) :
    response12 ψ a b x 0 l (-l) d + response12 ψ a b y 0 l (-l) d=0 := by
  rw [explicit12,explicit12,show d*y= -(d*x) by linear_combination d*pair,
    show l*(y-a)=l*(b-x) by linear_combination l*pair-l*holes,
    show l*(b-y)=l*(x-a) by linear_combination l*holes-l*pair,odd_flip12]
  ring

theorem skew_wave12 (hp : IsPrimitiveRoot ψ 7) (r : I) :
    oddWave ψ r * (-oddWave ψ (3*r) + -oddWave ψ r + -oddWave ψ (3*r)) +
    oddWave ψ (2*r) * (-oddWave ψ (3*r) + oddWave ψ r + oddWave ψ (2*r))=0 := by
  have seven : (7:I)=0 := by decide
  have eq13 := odd_mul12 hp r (3*r)
  rw [show r+3*r= -(3*r) by linear_combination r*seven,
    show r-3*r= -(2*r) by ring,pair_flip12,pair_flip12] at eq13
  have eq11 := odd_mul12 hp r r
  rw [show r+r=2*r by ring,sub_self] at eq11
  have eq23 := odd_mul12 hp (2*r) (3*r)
  rw [show 2*r+3*r= -(2*r) by linear_combination r*seven,
    show 2*r-3*r= -r by ring,pair_flip12,pair_flip12] at eq23
  have eq21 := odd_mul12 hp (2*r) r
  rw [show 2*r+r=3*r by ring,show 2*r-r=r by ring] at eq21
  have eq22 := odd_mul12 hp (2*r) (2*r)
  rw [show 2*r+2*r= -(3*r) by linear_combination r*seven,sub_self,pair_flip12] at eq22
  linear_combination -2*eq13 - eq11 - eq23 + eq21 + eq22

theorem skew_cancel12 (hp : IsPrimitiveRoot ψ 7) (A d : I) :
    response12 ψ (-(2*A)) (3*A) A 0 (2*d) (-(2*d)) d +
    response12 ψ (-(2*A)) (3*A) (2*A) 0 (2*d) (-(2*d)) d=0 := by
  have seven : (7:I)=0 := by decide
  rw [explicit12,explicit12,
    show 2*d*(-(2*A)-3*A)= -(3*(d*A)) by linear_combination -(d*A)*seven,
    show 2*d*(A- -(2*A))= -(d*A) by linear_combination (d*A)*seven,
    show 2*d*(3*A-A)= -(3*(d*A)) by linear_combination (d*A)*seven,
    show 2*d*(2*A- -(2*A))=d*A by linear_combination (d*A)*seven,
    show 2*d*(3*A-2*A)=2*(d*A) by ring,show d*(2*A)=2*(d*A) by ring]
  simp only [odd_flip12]
  exact skew_wave12 hp (d*A)

end RF.T41.Fourteen.Rows.Six
