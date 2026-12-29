module

public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Analysis.Complex.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Six

/-- Work directly over ℂ. A valuation subring dominating the integer prime
at two suffices; it need not carry a discrete or real-valued valuation. -/
theorem placeAtTwo : ∃ B : ValuationSubring ℂ, B.valuation 2 < 1 := by
  let A : Subring ℂ := (Int.castRingHom ℂ).range
  let I : Ideal A := Ideal.span ({2} : Set A)
  have hi : I ≠ ⊤ := by
    intro he
    have h1 : (1 : A) ∈ I := by rw [he]; simp
    obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp h1
    obtain ⟨n,hn⟩ := r.property
    have hn' : (n : ℂ) = (r : ℂ) := hn
    have h := congrArg A.subtype hr
    rw [map_one, map_mul, map_ofNat] at h
    change (1 : ℂ) = 2 * (r : ℂ) at h
    rw [← hn'] at h
    have hd : (1 : ℤ) = 2*n := by
      have e : ((1 : ℤ) : ℂ) = ((2*n : ℤ) : ℂ) := by norm_num; exact h
      exact Int.cast_injective e
    omega
  obtain ⟨B,_,hb⟩ := Ideal.image_subset_nonunits_valuationSubring I hi
  refine ⟨B,B.mem_nonunits_iff.mp (hb ?_)⟩
  refine ⟨2,Ideal.subset_span (Set.mem_singleton _),?_⟩
  exact map_ofNat A.subtype 2

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Six
