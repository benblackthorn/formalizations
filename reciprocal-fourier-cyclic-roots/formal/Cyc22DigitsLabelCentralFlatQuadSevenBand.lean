module

public import Cyc22DigitsLabelCentralFlatQuadSevenParity

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Low

variable {q : C22ProjectiveRoot} {b x y : ℂ}

/-- Membership in the integral phase span of one actual complex value. -/
@[expose] def Band (q : C22ProjectiveRoot) (b x : ℂ) : Prop :=
  ∃ a, Whole q a ∧ x=b*a

theorem Band.self (q : C22ProjectiveRoot) (b : ℂ) : Band q b b :=
  ⟨1,Whole.one _,(mul_one _).symm⟩

theorem Band.zero (q : C22ProjectiveRoot) (b : ℂ) : Band q b 0 :=
  ⟨0,Whole.zero _,(mul_zero _).symm⟩

theorem Band.add (hx : Band q b x) (hy : Band q b y) : Band q b (x+y) := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨c,hc,rfl⟩ := hy
  exact ⟨a+c,ha.add hc,(mul_add _ _ _).symm⟩

theorem Band.sub (hx : Band q b x) (hy : Band q b y) : Band q b (x-y) := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨c,hc,rfl⟩ := hy
  exact ⟨a-c,ha.sub hc,(mul_sub _ _ _).symm⟩

theorem Band.neg (hx : Band q b x) : Band q b (-x) := by
  simpa only [zero_sub] using (Band.zero q b).sub hx

theorem Band.scale (hx : Band q b x) (hy : Whole q y) : Band q b (x*y) := by
  obtain ⟨a,ha,rfl⟩ := hx
  exact ⟨a*y,ha.mul hy,mul_assoc _ _ _⟩

theorem Band.eleven (hx : Band q b x) : Band q b (11*x) := by
  rw [mul_comm]
  exact hx.scale (Whole.eleven _)

theorem Band.twice (hx : Band q b x) : Band q (2*b) (2*x) := by
  obtain ⟨a,ha,rfl⟩ := hx
  exact ⟨a,ha,(mul_assoc _ _ _).symm⟩

theorem Band.sum {I : Type} (S : Finset I) (f : I → ℂ)
    (hf : ∀ i ∈ S, Band q b (f i)) : Band q b (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Band.zero q b
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf _ (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem Band.impossible (hb : b ≠ 0) (h : Band q (2*b) (11^3*b)) : False := by
  obtain ⟨a,ha,he⟩ := h
  apply odd_price ha
  apply mul_right_cancel₀ hb
  rw [he]
  ring

/-- Integral inversion on the labelled pair of rows and columns. -/
theorem two_by_two {r s i j : F} (hr : r ≠ s) (hi : i ≠ j)
    (hx : Band q b (x*capWave q (r*i) + y*capWave q (r*j)))
    (hy : Band q b (x*capWave q (s*i) + y*capWave q (s*j))) :
    Band q b (11*x) := by
  have hn : r*i+s*j ≠ s*i+r*j := by
    apply sub_ne_zero.mp
    rw [show r*i+s*j-(s*i+r*j) = (r-s)*(i-j) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hr) (sub_ne_zero.mpr hi)
  obtain ⟨a,ha,e⟩ := clear_price q hn
  rw [capWave_add,capWave_add] at e
  have h := ((hx.scale (Whole.wave q (s*j))).sub (hy.scale (Whole.wave q (r*j)))).scale ha
  rw [← e]
  convert h using 1
  ring

theorem two_axes {r s i j : F} (hr : r ≠ s) (hi : i ≠ j)
    (hx : Band q b (x*capWave q (r*i) + y*capWave q (r*j)))
    (hy : Band q b (x*capWave q (s*i) + y*capWave q (s*j))) :
    Band q b (11*x) ∧ Band q b (11*y) := by
  refine ⟨two_by_two hr hi hx hy,two_by_two (y := x) hr hi.symm ?_ ?_⟩
  · rw [add_comm]; exact hx
  · rw [add_comm]; exact hy

end Low

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
