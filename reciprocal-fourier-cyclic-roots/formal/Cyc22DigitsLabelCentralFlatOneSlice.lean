module

public import Cyc22DigitsLabelCentralFlatOneJoint

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Fix b,c,u,v,Y. Sum over the literal choices of the
negative singleton set and the omitted two-set. -/
theorem one_slice (q : C22ProjectiveRoot) (f : ℕ × ℕ → ℤ) (w : ℤ)
    (b c : Bool) {u v : F} (huv : u ≠ v) (Y : Keys) (hy : Y ∈ keyPairs) :
    (∑ C ∈ chartBank, ∑ T ∈ keyPairs, oneCell q f w b c u v Y C T) =
      17*f (0,0) + 3*f (1,0) + 6*f (2,1) + 14*w := by
  obtain ⟨y,z,hyz,rfl⟩ := Finset.card_eq_two.mp (pairs_mem.mp hy)
  have hh (C : Keys) (_ : C ∈ chartBank) := route_omissions q f w b c u v hyz C
  rw [Finset.sum_congr rfl hh]
  apply tariff_sum _ f w
  · intro C hc
    have hs := chart_bound (chart_members.mpr (Or.inl hc))
    have h := route_follows q f w b c huv hyz hs
    rw [rate_add f w hc.no_orbit] at h
    exact h.stem_sum q hc
  · have h := route_follows q f w b c huv hyz symmetric_band
    rw [rate_add f w fixed_no_orbit] at h
    exact h.symmetric_sum q
  · have h := route_follows q f w b c huv hyz punctured_band
    rw [rate_only f w (C := punctured) (.inl rfl)] at h
    exact h.puncture_sum
  · have h := route_follows q f w b c huv hyz reflected_band
    rw [rate_only f w (C := reflectedPuncture) (.inr rfl)] at h
    exact h.reflected_sum

theorem one_marks (q : C22ProjectiveRoot) (f : ℕ × ℕ → ℤ) (w : ℤ) (b c : Bool)
    (d : F × F) (hd : d ∈ doubleHole) :
    (∑ Y ∈ keyPairs, ∑ C ∈ chartBank, ∑ T ∈ keyPairs, oneCell q f w b c d.1 d.2 Y C T) =
      55*(17*f (0,0) + 3*f (1,0) + 6*f (2,1) + 14*w) := by
  obtain ⟨u,v⟩ := d
  have hv := double_mem.mp hd
  rw [Finset.sum_congr rfl (one_slice q f w b c hv),Finset.sum_const,pairs_card,
    nsmul_eq_mul]; norm_num

theorem one_parities (q : C22ProjectiveRoot) (f : ℕ × ℕ → ℤ) (w : ℤ) (b c : Bool) :
    (∑ d ∈ doubleHole, ∑ Y ∈ keyPairs, ∑ C ∈ chartBank, ∑ T ∈ keyPairs,
      oneCell q f w b c d.1 d.2 Y C T) =
      110*(55*(17*f (0,0) + 3*f (1,0) + 6*f (2,1) + 14*w)) := by
  rw [Finset.sum_congr rfl (one_marks q f w b c),Finset.sum_const,double_card,
    nsmul_eq_mul]; norm_num

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
