module

public import Order25SpectrumMoments
public import Order25FifthProfileStatement

public section

/- Point interpolation on the original (s,k) axes. No table normalization is a hypothesis. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity

open General (letter basic)
open General.UniformCase (moment spike)
open LegendrePairs.Order25.FifthCensus.ProfileData (strip plain)

/-- Read the offset table with separate row and fibre arguments. -/
@[expose]
def axes (T : PhaseTable) : F → F → F := fun s k => T (s,k)

/-- The phase ax²y² + bx³y² + cx²y³ with only the three low mixed terms. -/
@[expose]
def sparse (a b c : F) : PhaseTable := fun p =>
  a*p.1^2*p.2^2 + b*p.1^3*p.2^2 + c*p.1^2*p.2^3

/-- The terms of degree at least two in s in the expansion of (s−x)⁴. -/
def high (s x : F) : F := s^2*x^2+s^3*x+s^4

theorem point (s x : F) : spike x s = 1-x^4-s*x^3-high s x :=
  (show ∀ s x : F, spike x s = 1-x^4-s*x^3-high s x by decide) s x

theorem split (s k x y : F) :
    spike x s * spike y k = high s x * high k y +
      (high s x*(y^4-1) + spike y k*(1-x^4) + high s x*y^3*k + spike y k*(-x^3)*s) := by
  rw [point,point]
  ring

theorem parts (T : PhaseTable) (s k : F) :
    T (s,k) = moment T (fun x y => high s x * high k y) +
      (moment T (fun x y => high s x*(y^4-1)) +
       moment T (fun x y => spike y k*(1-x^4)) +
       moment T (fun x y => high s x*y^3)*k +
       moment T (fun x y => spike y k*(-x^3))*s) := by
  calc
    _ = moment T (fun x y => spike x s * spike y k) := by simp [moment,spike]
    _ = _ := by
      simp only [moment,Finset.sum_mul,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [split]
      ring

/-- The three low total degree terms of the phase quotient, recovered by moments. -/
@[expose]
def core (T : PhaseTable) : PhaseTable :=
  sparse (moment T (fun x y => x^2*y^2))
    (moment T (fun x y => x*y^2)) (moment T (fun x y => x^2*y))

theorem high_read (T : PhaseTable) (s k : F) :
    moment T (fun x y => high s x * high k y) =
      core T (s,k) +
      (moment T (fun x _ => x^2)*s^2*k^4 + moment T (fun x y => x*y)*s^3*k^3 +
       moment T (fun x _ => x)*s^3*k^4 + moment T (fun _ y => y^2)*s^4*k^2 +
       moment T (fun _ y => y)*s^4*k^3 + moment T (fun _ _ => 1)*s^4*k^4) := by
  simp only [core,sparse,moment,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold high
  ring

theorem residual {T : PhaseTable} (e : EmptySix T) :
    strip plain (axes (core T)) (axes T) := by
  refine ⟨fun s => moment T (fun x y => high s x*(y^4-1)),
          fun k => moment T (fun x y => spike y k*(1-x^4)),
          fun s => moment T (fun x y => high s x*y^3),
          fun k => moment T (fun x y => spike y k*(-x^3)),?_⟩
  intro s k
  have h := parts T s k
  rw [high_read,e.one,e.row,e.col,e.cross,e.rowSq,e.colSq] at h
  simp only [axes,plain,Equiv.refl_apply]
  exact h.trans (by ring)

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity
end
