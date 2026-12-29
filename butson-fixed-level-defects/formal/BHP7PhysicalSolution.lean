module

public import BHP7PhysicalStatement
import BHP7QuadraticComparison
import BHP7MarkedGapSolution

noncomputable section

namespace BHP7Printed
open BHP7Quadratic (Axis product)
open BHP3Printed (BH)

private theorem upgrade {m : ℕ} {K : Matrix (Fin m) (Fin m) ℝ} {a : Axis m}
    (hb : BH (product K) 8) (h : BHP7Quadratic.MarkedGap.conclusionAt K a) :
    atMark 8 K a := by
  refine ⟨?_, h.2⟩
  constructor
  · refine ⟨by decide, fun _ => 1, fun _ => 1, by simp, by simp, ?_⟩
    have same : (Matrix.of fun i j => (1 : ℂ) * product K i j * 1) = product K := by
      apply Matrix.ext
      intro i j
      change (1 : ℂ) * product K i j * 1 = product K i j
      rw [one_mul, mul_one]
    change BH (Matrix.of fun i j => (1 : ℂ) * product K i j * 1) 8
    rw [same]
    exact hb
  · intro k hk
    obtain ⟨pos, r, c, hr, hc, phased⟩ := hk
    exact h.1.2 ⟨pos, r, c, hr, hc, phased.2.2⟩

public theorem physical_levels :
    (∀ (m : ℕ) (hm : 0 < m) (K : Matrix (Fin m) (Fin m) ℝ),
      BHP7Quadratic.realHadamard K →
        BH (product K) 8 ∧ atMark 8 K (⟨0,hm⟩,0)) ∧
    ∀ r : ℕ, ∃ K : Matrix (Fin (2^r)) (Fin (2^r)) ℝ,
      BHP7Quadratic.realHadamard K ∧ BH (product K) 8 ∧ atMark 8 K (0,0) := by
  have old := BHP7Quadratic.MarkedGap.Solution.answer
  constructor
  · intro m hm K hK
    have hb := BHP7Quadratic.actual_BH K hK
    exact ⟨hb, upgrade hb (old.1 m hm K hK)⟩
  · intro r
    obtain ⟨K, hK, h⟩ := old.2 r
    have hb := BHP7Quadratic.actual_BH K hK
    exact ⟨K, hK, hb, upgrade hb h⟩

public theorem solution : statement := by
  constructor
  · intro m hm K hK
    exact (physical_levels.1 m hm K hK).2
  · intro r
    obtain ⟨K, hK, _, h⟩ := physical_levels.2 r
    exact ⟨K, hK, h⟩

end BHP7Printed
