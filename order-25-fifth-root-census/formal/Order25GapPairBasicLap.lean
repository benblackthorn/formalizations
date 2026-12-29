module

public import Order25GapPairGeneralPlace
import Order25LinesMoments

public section

/- Uniform colour, with raw offsets. The actual one-clock output frequency is p,
   and the displacement is (p₂,p₁). -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.General.UniformCase

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open LegendrePairs.Order25.Lines (tone tone_zero tone_add tone_inj)

/-- The point reached after i steps with increment (p₂,p₁). -/
@[expose]
def pt (a p : Axis) (i : F) : Axis := (a.1+i*p.2,a.2+i*p.1)
/-- The mixed difference of T on consecutive points of the line. -/
@[expose]
def leg (T : PhaseTable) (a p : Axis) (i : F) : F :=
  toll T (pt a p i) (pt a p (i+1))
/-- Sum the five mixed differences on the line with initial point a and frequency p. -/
@[expose]
def bill (T : PhaseTable) (a p : Axis) : F := ∑ i, leg T a p i

theorem plus (a p : Axis) (i j : F) : pt (pt a p i) p j = pt a p (j+i) := by
  apply Prod.ext <;> simp only [pt] <;> ring

theorem pt_zero (a p : Axis) : pt a p 0 = a := by simp [pt]

theorem origin_leg (T : PhaseTable) (a p : Axis) (i j : F) :
    leg T (pt a p i) p j = leg T a p (j+i) := by
  simp only [leg,plus,show j+1+i=j+i+1 by ring]

/-- Translation by i permutes the five positions in a cycle. -/
@[expose]
def rotate (i : F) : Equiv.Perm F where
  toFun x := x+i
  invFun x := x-i
  left_inv x := by simp
  right_inv x := by simp

theorem invariant (T : PhaseTable) (a p : Axis) (i : F) :
    bill T (pt a p i) p = bill T a p := by
  simp only [bill,origin_leg]
  exact Equiv.sum_comp (rotate i) (leg T a p)

theorem step_at (T : PhaseTable) (x : Modes) (a p : Axis) :
    step basic T x a p = tone (-leg T a p 0) * x (pt a p 1) p := by
  have to₁ : startRay basic a (pt a p 1) = p := by
    change (a.2+1*p.1-a.2,a.1+1*p.2-a.1)=p
    rw [one_mul,one_mul,show a.2+p.1-a.2=p.1 by ring,show a.1+p.2-a.1=p.2 by ring]
  have to₂ : endRay basic a (pt a p 1) = p := to₁
  simpa only [to₁,to₂,leg,pt_zero,zero_add] using
    step_on_ray basic T x a (pt a p 1)

theorem paid {T : PhaseTable} {x : Modes} (ok : Paths basic T x)
    (a p : Axis) (nz : x a p ≠ 0) : bill T a p = 0 := by
  have eq := (steady basic T x).mpr ok
  let f := fun i => x (pt a p i) p
  let l := leg T a p
  have run (i j : F) (e : i+1=j) : f i = tone (-l i)*f j := by
    have t := step_at T x (pt a p i) p
    rw [eq,origin_leg,zero_add,plus,add_comm (1:F),e] at t
    exact t
  have sum : -l 0 + -l 1 + -l 2 + -l 3 + -l 4 = -(bill T a p) := by
    rw [bill,LegendrePairs.Order25.Lines.five_sum]
    unfold l
    ring
  have reset : f 0 = tone (-(bill T a p))*f 0 := by
    calc
      f 0 = tone (-l 0)*f 1 := run 0 1 (by decide)
      _ = _ := by
        rw [run 1 2 (by decide),run 2 3 (by decide),run 3 4 (by decide),run 4 0 (by decide),
          ← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,
          ← tone_add,← tone_add,← tone_add,← tone_add,sum]
  have nz₀ : f 0 ≠ 0 := by simpa only [f,pt_zero] using nz
  have unity : tone (-(bill T a p)) = tone 0 := by
    apply mul_right_cancel₀ nz₀
    rw [tone_zero,one_mul]
    exact reset.symm
  exact neg_eq_zero.mp (tone_inj unity)

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.General.UniformCase
end
