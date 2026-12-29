module

public import Order25SpectrumAffine
import Order25LinesMoments

public section

/- The mixed difference of each sparse phase has degree at most three on the
   moving line. All steps including the pure directions are handled. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity

open General (letter basic toll)
open General.UniformCase (pt bill leg diagonalized spectrum)
open LegendrePairs.Order25.Lines (five_sum)

theorem short (a b c d e : F) : (∑ i : F, (a+b*i)*(c+d*i+e*i^2))=0 := by
  have z₀ : (∑ _i : F, (1:F))=0 := by rw [LegendrePairs.Order25.Lines.five_sum]; decide
  have z₁ : (∑ i : F, i)=0 := by rw [LegendrePairs.Order25.Lines.five_sum]; decide
  have z₂ : (∑ i : F, i^2)=0 := by rw [LegendrePairs.Order25.Lines.five_sum]; decide
  have z₃ : (∑ i : F, i^3)=0 := by rw [LegendrePairs.Order25.Lines.five_sum]; decide
  have eq (i : F) : (a+b*i)*(c+d*i+e*i^2) =
      a*c*1 + (a*d+b*c)*i + (a*e+b*d)*i^2 + b*e*i^3 := by ring
  have one : (∑ i : F, (a*d+b*c)*i) = 0 := (Finset.mul_sum _ _ _).symm.trans
    (by rw [z₁,mul_zero])
  simp only [eq,Finset.sum_add_distrib,one,← Finset.mul_sum,z₀,z₂,z₃,mul_zero,add_zero]

/-- The linear factor left after extracting t from the forward difference of (x + it)². -/
def L (x t i : F) := (2*x+t) + 2*t*i
/-- The quadratic factor left after extracting t from the forward difference of (x + it)³. -/
def Q (x t i : F) := (3*x^2+3*t*x+t^2)+(6*x*t+3*t^2)*i+(3*t^2)*i^2

theorem quadratic (x t y r : F) : (∑ i : F, L x t i * L y r i)=0 := by
  simpa only [L,zero_mul,add_zero] using short (2*x+t) (2*t) (2*y+r) (2*r) 0

theorem cubic (x t y r : F) : (∑ i : F, L x t i * Q y r i)=0 :=
  short (2*x+t) (2*t) (3*y^2+3*r*y+r^2) (6*y*r+3*r^2) (3*r^2)

theorem clean (a b c : F) (s p : Axis) : bill (sparse a b c) s p = 0 := by
  rcases s with ⟨x,y⟩
  rcases p with ⟨r,t⟩
  have eq (i : F) : leg (sparse a b c) (x,y) (r,t) i =
      a*t*r*(L x t i*L y r i) + b*t*r*(L y r i*Q x t i) + c*t*r*(L x t i*Q y r i) := by
    simp only [leg,toll,pt,sparse,L,Q]
    ring
  simp only [bill,eq,Finset.sum_add_distrib,← Finset.mul_sum,quadratic,cubic,mul_zero,add_zero]

theorem at_sparse (a b c : F) : (angular phase (abc a b c) 1).charpoly = fourier :=
  (diagonalized (clean a b c)).trans spectrum

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity
end
