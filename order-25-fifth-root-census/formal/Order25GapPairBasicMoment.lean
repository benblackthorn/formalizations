module

public import Order25GapPairBasicLap

public section

/- A finite-difference moment identity on every literal offset table. No row,
   column or gauge term has to be removed first. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.General.UniformCase

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- The indicator of equality between two field elements. -/
@[expose]
def spike (s x : F) : F := if s=x then 1 else 0

theorem stencil (s x d : F) :
    2*spike s x - spike s (x-d) - spike s (x+d) = 2*d^2*((s-x)^2+d^2) :=
  (show ∀ s x d : F, 2*spike s x - spike s (x-d) - spike s (x+d) =
    2*d^2*((s-x)^2+d^2) by decide) s x d

theorem select (T : PhaseTable) (k x : F) :
    (∑ s, T (s,k)*spike s x) = T (x,k) := by simp [spike]

theorem weighted (T : PhaseTable) (k x d : F) :
    (T (x,k)-T (x-d,k)) + (T (x,k)-T (x+d,k)) =
    2*d^2 * ∑ s : F, T (s,k)*((s-x)^2+d^2) := by
  calc
    _ = (∑ s, (T (s,k)*spike s x - T (s,k)*spike s (x-d) +
      (T (s,k)*spike s x - T (s,k)*spike s (x+d)))) := by
        simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,select]
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      calc
        _ = T (s,k)*(2*spike s x - spike s (x-d) - spike s (x+d)) := by ring
        _ = _ := by rw [stencil]; ring

/-- Reindex the five fibres by multiples of the nonzero step h. -/
def byStep (h : NZ) : Equiv.Perm F where
  toFun i := i*h.val
  invFun k := k/h.val
  left_inv i := mul_div_cancel_right₀ i h.property
  right_inv k := div_mul_cancel₀ k h.property

/-- Sum the phase table weighted by a test function in the row and fibre coordinates. -/
@[expose]
def moment (T : PhaseTable) (f : F → F → F) : F :=
  ∑ k : F, ∑ s : F, T (s,k)*f s k

theorem moment_read (T : PhaseTable) (s c : F) (h : NZ) :
    bill T (s,0) (h.val,c*h.val) =
    2*(c*h.val)^2 * moment T (fun t k => (t-(s+c*k))^2+(c*h.val)^2) := by
  let b := fun k => T (s+c*k,k) - T (s+c*k-c*h.val,k)
  let f := fun k => T (s+c*k,k) - T (s+c*k+c*h.val,k)
  have diff (i : F) : leg T (s,0) (h.val,c*h.val) i =
      b ((i+1)*h.val)+f (i*h.val) := by
    have move : s+(i+1)*(c*h.val) = s+c*(i*h.val)+c*h.val := by ring
    have back : s+c*((i+1)*h.val)-c*h.val = s+c*(i*h.val) := by ring
    have same : s+(i+1)*(c*h.val) = s+c*((i+1)*h.val) := by ring
    have pair : T (s+(i+1)*(c*h.val),i*h.val) =
        T (s+c*(i*h.val)+c*h.val,i*h.val) := by rw [move]
    have tip : T (s+(i+1)*(c*h.val),(i+1)*h.val) =
        T (s+c*((i+1)*h.val),(i+1)*h.val) := by rw [same]
    simp only [leg,toll,pt,zero_add,b,f,back]
    rw [pair,tip,show i*(c*h.val)=c*(i*h.val) by ring]
    ring
  have stepB : (∑ i : F, b ((i+1)*h.val)) = ∑ k : F, b k :=
    Equiv.sum_comp ((rotate 1).trans (byStep h)) b
  have stepF : (∑ i : F, f (i*h.val)) = ∑ k : F, f k := Equiv.sum_comp (byStep h) f
  rw [bill]
  simp only [diff,Finset.sum_add_distrib,stepB,stepF]
  rw [← Finset.sum_add_distrib,moment,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => weighted T k (s+c*k) (c*h.val)

/-- Six scaled moments determine the sum of the mixed differences on each line. -/
structure Charges where
  /-- The sum of all phase offsets, the coefficient of a² in the line polynomial. -/
  total : F
  /-- The moment with weight −2s, the coefficient of the intercept alone. -/
  horiz : F
  /-- The moment with weight −2sk, the coefficient of the slope alone. -/
  vert : F
  /-- The moment with weight 2k, the coefficient of the product of intercept and slope. -/
  skew : F
  /-- The moment with weight k² contributes to the squared slope. -/
  axis : F
  /-- The moment with weight s² is the constant term. -/
  bias : F

/-- Evaluate the six weighted sums of T against the constant, linear and quadratic monomials. -/
@[expose]
def moments (T : PhaseTable) : Charges where
  total := moment T (fun _ _ => 1)
  horiz := moment T (fun s _ => -(2*s))
  vert := moment T (fun s k => -(2*s*k))
  skew := moment T (fun _ k => 2*k)
  axis := moment T (fun _ k => k^2)
  bias := moment T (fun s _ => s^2)

/-- The polynomial in intercept a, slope c and step h left after removing the factor 2(ch)². -/
@[expose]
def poly (m : Charges) (a c h : F) : F :=
  (m.total*c^2)*h^2 + m.total*a^2 + (m.horiz + m.skew*c)*a +
    m.axis*c^2 + m.vert*c + m.bias

theorem expand (T : PhaseTable) (a c h : F) :
    moment T (fun s k => (s-(a+c*k))^2 + (c*h)^2) = poly (moments T) a c h := by
  simp only [poly,moments,moment,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

theorem exact_bill (T : PhaseTable) (s c : F) (h : NZ) :
    bill T (s,0) (h.val,c*h.val) =
      2*(c*h.val)^2 * poly (moments T) s c h.val := by
  rw [moment_read,expand]

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.General.UniformCase
end
