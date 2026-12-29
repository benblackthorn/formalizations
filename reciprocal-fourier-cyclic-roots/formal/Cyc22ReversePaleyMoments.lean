module

public import Cyc22DigitsLabelCentralFlatQuadSevenMoments
public import Cyc22ReversePaleySeven

/-! Recover each three-point shifted chart from its centered moments. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley

open CentralFold.QuadJets.Seven.Low renaming total → sumKeys

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Mirror

attribute [local instance] primeFact

/-- Three positions at offsets zero, one and three times the step. -/
abbrev tri (r d : F) : Keys := {r,r+d,r+3*d}
/-- Power sum after tripling each residue and subtracting the total. -/
abbrev moment (D : Keys) (i : ℕ) : F := ∑ x ∈ D, (3*x - sumKeys D)^i

theorem tri_sep (r : F) {d : F} (hd : d ≠ 0) :
    r ≠ r+d ∧ r ≠ r+3*d ∧ r+d ≠ r+3*d := by
  have h3 : 3*d ≠ 0 := mul_ne_zero (by decide) hd
  have h2 : 2*d ≠ 0 := twice_live hd
  refine ⟨?_,?_,?_⟩
  · intro h
    apply hd
    linear_combination -h
  · intro h
    apply h3
    linear_combination -h
  intro h
  apply h2
  linear_combination -h

theorem tri_size (r : F) {d : F} (hd : d ≠ 0) : (tri r d).card = 3 := by
  obtain ⟨h1,h2,h3⟩ := tri_sep r hd
  simp [tri,h1,h2,h3]

theorem tri_sum (r : F) {d : F} (hd : d ≠ 0) : sumKeys (tri r d) = 3*r+4*d := by
  obtain ⟨h1,h2,h3⟩ := tri_sep r hd
  simp [sumKeys,tri,h1,h2,h3]
  ring

theorem tri_moments (r : F) {d : F} (hd : d ≠ 0) :
    moment (tri r d) 2 = 42*d^2 ∧ moment (tri r d) 3 = 60*d^3 := by
  obtain ⟨h1,h2,h3⟩ := tri_sep r hd
  unfold moment
  rw [tri_sum r hd]
  constructor <;> simp [tri,h1,h2,h3] <;> ring

theorem tri_unique {r d s t : F} (hd : d ≠ 0) (ht : t ≠ 0)
    (h : tri r d = tri s t) : r = s ∧ d = t := by
  have h2 : moment (tri r d) 2 = moment (tri s t) 2 := congrArg (fun T => moment T 2) h
  have h3 : moment (tri r d) 3 = moment (tri s t) 3 := congrArg (fun T => moment T 3) h
  rw [(tri_moments r hd).1,(tri_moments s ht).1] at h2
  rw [(tri_moments r hd).2,(tri_moments s ht).2] at h3
  have hs := mul_left_cancel₀ (show (42 : F) ≠ 0 by decide) h2
  have hc := mul_left_cancel₀ (show (60 : F) ≠ 0 by decide) h3
  have he : d = t := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd)
    linear_combination hc - t * hs
  have ha := congrArg sumKeys h
  rw [tri_sum r hd,tri_sum s ht,he] at ha
  exact ⟨mul_left_cancel₀ (show (3 : F) ≠ 0 by decide) (add_right_cancel ha),he⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley
