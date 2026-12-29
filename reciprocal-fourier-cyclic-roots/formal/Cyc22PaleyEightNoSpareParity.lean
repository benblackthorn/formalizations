module

public import Cyc22PaleyEightNoSpareStaircase
public import Cyc22DigitsLabelCentralFlatJetOrbit

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

variable {a b c : F} {y : CentralFold.TripleJets.Labels}

theorem dodge (hy : Clean y) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    dotAt y a b c ≠ dotAt y a c b ∧
    dotAt y a b c ≠ dotAt y c b a ∧
    dotAt y a b c ≠ dotAt y b a c := by
  refine ⟨?_,?_,?_⟩
  · intro h
    unfold dotAt at h
    exact mul_ne_zero (sub_ne_zero.mpr hbc) (sub_ne_zero.mpr hy.2.2)
      (by linear_combination h)
  · intro h
    unfold dotAt at h
    exact mul_ne_zero (sub_ne_zero.mpr hac) (sub_ne_zero.mpr hy.2.1)
      (by linear_combination h)
  intro h
  unfold dotAt at h
  exact mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hy.1)
    (by linear_combination h)

/-- Every positive permutation exponent differs from every negative
one. Repetitions within a sign do not affect the value three. -/
abbrev selectPositive (y : CentralFold.TripleJets.Labels) (a b c u : F) : ℤ :=
  if u = dotAt y a b c ∨ u = dotAt y b c a ∨ u = dotAt y c a b then 1 else 0

theorem odd_minor (hy : Clean y) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    pairWith (selectPositive y a b c) (orbit y a b c) = 3 := by
  obtain ⟨s₀,s₁,s₂⟩ := dodge hy hab hac hbc
  obtain ⟨t₀,t₁,t₂⟩ := dodge hy hbc hab.symm hac.symm
  obtain ⟨u₀,u₁,u₂⟩ := dodge hy hac.symm hbc.symm hab
  rw [orbit_at]
  unfold selectPositive
  rw [ite_eq_left (Or.inl rfl),ite_eq_left (Or.inr (Or.inl rfl)),ite_eq_left (Or.inr (Or.inr rfl))]
  have a₀ : ¬ (dotAt y a c b = dotAt y a b c ∨ dotAt y a c b = dotAt y b c a ∨
      dotAt y a c b = dotAt y c a b) :=
    fun h => h.elim s₀.symm (fun h => h.elim t₁.symm u₂.symm)
  have a₁ : ¬ (dotAt y c b a = dotAt y a b c ∨ dotAt y c b a = dotAt y b c a ∨
      dotAt y c b a = dotAt y c a b) :=
    fun h => h.elim s₁.symm (fun h => h.elim t₂.symm u₀.symm)
  have a₂ : ¬ (dotAt y b a c = dotAt y a b c ∨ dotAt y b a c = dotAt y b c a ∨
      dotAt y b a c = dotAt y c a b) :=
    fun h => h.elim s₂.symm (fun h => h.elim t₀.symm u₁.symm)
  rw [ite_eq_right a₀,ite_eq_right a₁,ite_eq_right a₂]; norm_num

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
