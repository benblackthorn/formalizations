module

public import RFAffineLog

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Decone

open Module LocalChart

namespace Patch

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E} (P : Patch L)
  {S : Type*} [CommRing S] [Algebra ℂ S]

omit [DecidableEq I] in
/-- Euler contraction over any test algebra. It uses every labelled
reciprocal, including the one defining the decone. -/
theorem euler (η : I → ℂ) (x : P.K → S) (h : I → S)
    (hu : ∀ i, P.atCoords x (L i) * h i = 1) :
    form L η h P.o + ∑ k, x k * form L η h (P.b k) = algebraMap ℂ S (∑ i, η i) := by
  simp only [form_apply, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    _ = η i • (P.atCoords x (L i) * h i) := by
      rw [at_apply, add_mul, smul_add, Finset.sum_mul, Finset.smul_sum]
      congr 1
      · simp only [Algebra.smul_def, map_mul, mul_assoc]
      · refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Algebra.smul_def, map_mul]
        ring
    _ = _ := by rw [hu, Algebra.smul_def, mul_one]

omit [DecidableEq I] in
theorem critical_iff (η : I → ℂ) (ht : ∑ i, η i = 0) (x : P.K → S) (h : I → S)
    (hu : ∀ i, P.atCoords x (L i) * h i = 1) :
    (∀ k, form L η h (P.b k) = 0) ↔ form L η h = 0 := by
  constructor
  · intro hb
    refine P.extend _ ?_ hb
    have e := P.euler η x h hu
    simpa only [hb, mul_zero, Finset.sum_const_zero, add_zero, ht, map_zero] using e
  · intro hc k
    rw [hc, LinearMap.zero_apply]

end Patch

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Decone
