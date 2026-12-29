module

public import Cyc22PaleyBandEightHighGrades
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenSix

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField

open Polynomial IntegralJet

open BandSeven.Parity

/-- The quartic uses K=y−x, with its actual elementary signs. -/
theorem quartic (p : Panel) {t : F} (ht : t ∈ p.points) :
    t^4 - p.total*t^3 + qa p*t^2 + qb p*t + qc p = 0 := by
  calc
    _ = (t-p.a)*(t-p.b)*(t-p.c)*(t-p.d) := by
      unfold Panel.total qa qb qc
      ring
    _ = 0 := by
      rw [Panel.mem] at ht
      rcases ht with h|h|h|h <;> simp [h]

theorem reduction (p : Panel) (u : IntegralDual p.points) (r n : ℕ) :
    slot u r (n+4) = p.total * slot u r (n+3) - qa p * slot u r (n+2) -
      qb p * slot u r (n+1) - qc p * slot u r n := by
  have hs : moment u r (n+4) =
      p.total * moment u r (n+3) - qa p * moment u r (n+2) -
      qb p * moment u r (n+1) - qc p * moment u r n := by
    simp only [IntegralJet.moment,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [pow_add]
    linear_combination (u.mu r t : F)*t^n*quartic p ht
  simp only [slot,hs,sub_div,mul_div_assoc]

theorem four_slots (p : Panel) (u : IntegralDual p.points) :
    slot u 3 4 = p.total ∧ slot u 2 4 = -qa p ∧ slot u 1 4 = -qb p ∧
    (p.total = 0 → slot u 3 5 = -qa p ∧ slot u 3 6 = -qb p) := by
  have lo (r n : ℕ) (hr : r < 4) (hn : n < 4) :
      slot u r n = if r = n then 1 else 0 :=
    slot_low (by rw [p.card]; exact hr) (by rw [p.card]; exact hn)
  have h₄ : slot u 3 4 = p.total := by
    rw [show 4 = 0+4 from rfl,reduction]
    simp +decide [lo]
  refine ⟨h₄,?_,?_,?_⟩
  · rw [show 4 = 0+4 from rfl,reduction]
    simp +decide [lo]
  · rw [show 4 = 0+4 from rfl,reduction]
    simp +decide [lo]
  · intro he
    constructor
    · rw [show 5 = 1+4 from rfl,reduction]
      simp +decide [lo,h₄,he]
    · rw [show 6 = 2+4 from rfl,reduction]
      simp +decide [lo,h₄,he]

end SevenSix

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
