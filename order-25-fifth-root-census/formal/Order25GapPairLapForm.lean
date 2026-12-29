module

public import Order25GapPairStripPull
public import Order25GapPairLap
import Order25GapPairStripTriangle

public section

/- Normalized power increments on one ordered five-step excursion.
   Exactly nine products of the three key differences suffice. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.Strips

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- The forward difference of n² for a unit step. -/
def L (n : F) : F := 2*n+1
/-- The forward difference of n³ for a unit step. -/
def Q (n : F) : F := 3*n^2+3*n+1
/-- The forward difference of n⁴ for a unit step. -/
def R (n : F) : F := 4*n^3+6*n^2+4*n+1

private theorem products :
    (∑ n, L n) = 0 ∧ (∑ n, Q n) = 0 ∧ (∑ n, R n) = 0 ∧
    (∑ n, L n*L n) = 0 ∧ (∑ n, L n*Q n) = 0 ∧ (∑ n, L n*R n) = 2 ∧
    (∑ n, Q n*L n) = 0 ∧ (∑ n, Q n*Q n) = 1 ∧ (∑ n, Q n*R n) = 0 ∧
    (∑ n, R n*L n) = 2 ∧ (∑ n, R n*Q n) = 0 ∧ (∑ n, R n*R n) = 2 := by decide

/-- A product of two linear combinations of the forward differences of powers. -/
def block (a b c d x y z n : F) : F :=
  (a+b*L n+c*Q n+d*R n)*(x*L n+y*Q n+z*R n)

theorem evaluate_block (a b c d x y z : F) :
    (∑ n, block a b c d x y z n) = 2*b*z+c*y+2*d*x+2*d*z := by
  obtain ⟨l,q,r,ll,lq,lr,ql,qq,qr,rl,rq,rr⟩ := products
  calc
    _ = ∑ n : F,
      (a*x*L n + a*y*Q n + a*z*R n +
       b*x*(L n*L n) + b*y*(L n*Q n) + b*z*(L n*R n) +
       c*x*(Q n*L n) + c*y*(Q n*Q n) + c*z*(Q n*R n) +
       d*x*(R n*L n) + d*y*(R n*Q n) + d*z*(R n*R n)) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        unfold block
        ring
    _ = _ := by
      simp only [Finset.sum_add_distrib,← Finset.mul_sum,l,q,r,ll,lq,lr,ql,qq,qr,rl,rq,rr]
      ring

/-- The mixed phase difference along step n from the exceptional fibre with increment (r,p). -/
@[expose]
def leg (d : Sheet) (s r p n : F) : F :=
  cross d (s+n*r,4+n*p) (s+n*r+r,4+n*p+p)

/-- The total mixed difference over one passage through the five fibres. -/
@[expose]
def lap (d : Sheet) (s r p : F) : F := ∑ n, leg d s r p n

theorem unfold_lap (d : Sheet) (s r p : F) :
    lap d s r p = Gauge.partialCost (leg d s r p) 4 + leg d s r p 4 := by
  have keys : (Finset.univ : Finset F) = {0,1,2,3,4} := by decide
  rw [lap,keys,Finset.sum_insert (by decide : (0:F) ∉ ({1,2,3,4} : Finset F)),
    Finset.sum_insert (by decide : (1:F) ∉ ({2,3,4} : Finset F)),
    Finset.sum_insert (by decide : (2:F) ∉ ({3,4} : Finset F)),
    Finset.sum_insert (by decide : (3:F) ∉ ({4} : Finset F)),Finset.sum_singleton]
  let f := leg d s r p
  change f 0 + (f 1 + (f 2 + (f 3 + f 4))) = f 0 + f 1 + f 2 + f 3 + f 4
  ring

private theorem delta_leg (d : Sheet) (a r p n : F) :
    leg d (a+1) r p n =
      (d (a+n*r+r) (n*p+p)-d (a+n*r) (n*p+p)) -
      (d (a+n*r+r) (n*p)-d (a+n*r) (n*p)) := by
  have start : (a+1+n*r,4+n*p) = slot (a+n*r) (n*p) := by
    unfold slot
    apply Prod.ext <;> dsimp <;> ring
  have finish : (a+1+n*r+r,4+n*p+p) = slot (a+n*r+r) (n*p+p) := by
    unfold slot
    apply Prod.ext <;> dsimp <;> ring
  rw [leg,start,finish,cross_slot]

theorem grouped (b : Eight) (a r p n : F) :
    leg (normal b) (a+1) r p n =
      block (2*a*r) (r^2) 0 0 (b.c22*p^2) (b.c23*p^3) (b.c24*p^4) n +
      block (3*a^2*r) (3*a*r^2) (r^3) 0 (b.c32*p^2) (b.c33*p^3) 0 n +
      block (4*a^3*r) (6*a^2*r^2) (4*a*r^3) (r^4) (b.c42*p^2) (b.c43*p^3) (b.c44*p^4) n := by
  rw [delta_leg]
  simp only [normal,block,L,Q,R]
  ring

/-- The passage sum in terms of the five coefficients outside the three-term family. -/
@[expose]
def charge (b : Eight) (a r p : F) : F :=
  2*(b.c24+b.c44*a^2)*r^2*p^4 + (b.c33+4*b.c43*a)*r^3*p^3 +
    2*r^4*(b.c42*p^2+b.c44*p^4)

theorem lap_polynomial (b : Eight) (a r p : F) :
    lap (normal b) (a+1) r p = charge b a r p := by
  simp only [lap,grouped,Finset.sum_add_distrib,evaluate_block]
  have twice : (2:F)*6=2 := by decide
  have term : 2*(6*a^2*r^2)=2*a^2*r^2 := by
    rw [← mul_assoc,← mul_assoc,twice]
  rw [term]
  unfold charge
  ring

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.Strips
end
