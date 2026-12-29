module

public import RFT31BoundedStatement
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Set.Finite.Lattice

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Reading

open PrimeSpectrum

open Polynomial

theorem sees (z : ℂ) (p : Polynomial ℂ) :
    spot z ∈ basicOpen p ↔ ¬p.IsRoot z := Iff.rfl

theorem farFromRoots {p : Polynomial ℂ} (hp : p ≠ 0) (B : ℝ) :
    ∃ z : ℂ, B < ‖z‖ ∧ ¬p.IsRoot z := by
  obtain ⟨M,hM⟩ := ((finite_setOfPred_isRoot hp).image fun x => ‖x‖).bddAbove
  obtain ⟨r,hr⟩ := exists_gt (max (max M B) 0)
  have h : ‖(r : ℂ)‖ = r := by
    rw [Complex.norm_real, Real.norm_of_nonneg ((le_max_right _ _).trans hr.le)]
  have hm := (le_max_left _ _).trans_lt hr
  refine ⟨r,((le_max_right _ _).trans_lt hm).trans_eq h.symm,?_⟩
  intro he
  have hx : ‖(r : ℂ)‖ ≤ M := hM ⟨(r : ℂ),he,rfl⟩
  exact (not_le.mpr ((le_max_left _ _).trans_lt hm)) (h.ge.trans hx)

theorem basicPiece (i : Polynomial ℂ) (s : Set (Polynomial ℂ)) (B : ℝ)
    (hb : ∀ z ∈ physical (↑(basicOpen i) \ ⋃ j ∈ s, ↑(basicOpen j)), ‖z‖ ≤ B) :
    (physical (↑(basicOpen i) \ ⋃ j ∈ s, ↑(basicOpen j))).Finite := by
  classical
  by_cases h : ∃ j ∈ s, j ≠ 0
  · obtain ⟨j,hj,hn⟩ := h
    apply (finite_setOfPred_isRoot hn).subset
    intro z hz
    by_contra hw
    exact hz.2 (Set.mem_iUnion₂.mpr ⟨j,hj,(sees z j).mpr hw⟩)
  by_cases hi : i = 0
  · subst i
    apply (Set.finite_empty.subset)
    intro z hz
    exact ((sees z 0).mp hz.1 (by simp [Polynomial.IsRoot.def])).elim
  obtain ⟨z,hz,hw⟩ := farFromRoots hi B
  exfalso
  apply hz.not_ge
  apply hb z
  refine ⟨(sees z i).mpr hw,?_⟩
  intro hm
  obtain ⟨j,hj,hv⟩ := Set.mem_iUnion₂.mp hm
  have he : j = 0 := Classical.byContradiction fun hn => h ⟨j,hj,hn⟩
  subst j
  exact (sees z 0).mp hv (by simp [Polynomial.IsRoot.def])

end Legendre.Kary.Signed.Laurent.FourierNewton.Reading
