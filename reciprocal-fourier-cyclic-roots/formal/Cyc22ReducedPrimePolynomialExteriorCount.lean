module

public import Cyc22PrimeInterpolation
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Data.ZMod.Basic

public section

/-! Post-reduction polynomial interface for C22 k9/k10. A degree representation of the reduced
word is a hypothesis. This file does not produce it from bandlimitation or assert that the
divided character lattice is saturated. Exterior label roots and their complementary quotient
roots are counted separately. A zero reduced row is explicitly allowed in the factorization. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Representation of a residue word by a polynomial within a given degree bound. -/
@[expose] def C22InReducedPolynomialSpace (d : ℕ) (w : ZMod 11 → ZMod 11) : Prop :=
  ∃ P : Polynomial (ZMod 11), P.natDegree ≤ d ∧ ∀ r, P.eval r = w r

/-- Sites where the reduced residue word vanishes. -/
@[expose] def c22ReducedZeroSites (w : ZMod 11 → ZMod 11) : Finset (ZMod 11) :=
  Finset.univ.filter (fun r => w r = 0)

/-- Monic factor formed from the specified exterior zeros. -/
@[expose] def c22ReducedExteriorFactor (Z : Finset (ZMod 11)) : Polynomial (ZMod 11) :=
  ∏ r ∈ Z, (Polynomial.X - Polynomial.C r)

private theorem c22_reduced_roots_subset (P : Polynomial (ZMod 11)) (hP : P ≠ 0)
    (Z : Finset (ZMod 11)) (hZ : ∀ r ∈ Z, P.eval r = 0) : Z.val ⊆ P.roots := by
  intro r hr
  exact (Polynomial.mem_roots hP).mpr (hZ r hr)

theorem c22_reduced_nonzero_zeroSites_card_le (d : ℕ) (w : ZMod 11 → ZMod 11)
    (hPoly : C22InReducedPolynomialSpace d w) (hLive : w ≠ 0) :
    (c22ReducedZeroSites w).card ≤ d := by
  obtain ⟨P,hDegree,hEval⟩ := hPoly
  have hP : P ≠ 0 := by
    intro hz
    apply hLive
    funext r
    simpa only [hz, Polynomial.eval_zero, Pi.zero_apply] using (hEval r).symm
  have hZ (r : ZMod 11) (hr : r ∈ c22ReducedZeroSites w) : P.eval r = 0 :=
    (hEval r).trans (Finset.mem_filter.mp hr).2
  exact (Polynomial.card_le_degree_of_subset_roots
    (c22_reduced_roots_subset P hP (c22ReducedZeroSites w) hZ)).trans hDegree

private theorem c22_exteriorFactor_eval_ne_zero (Z : Finset (ZMod 11))
    (r : ZMod 11) (hr : r ∉ Z) : (c22ReducedExteriorFactor Z).eval r ≠ 0 := by
  rw [c22ReducedExteriorFactor,Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro s hs
  simp only [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  exact sub_ne_zero.mpr (fun h => hr (h.symm ▸ hs))

private theorem c22_reduced_polynomial_divides_at_exterior (P : Polynomial (ZMod 11))
    (d : ℕ) (hDegree : P.natDegree ≤ d) (Z : Finset (ZMod 11)) (hZ : ∀ r ∈ Z, P.eval r = 0) :
    ∃ Q : Polynomial (ZMod 11), P = c22ReducedExteriorFactor Z * Q ∧ Q.natDegree ≤ d-Z.card := by
  classical
  by_cases hP : P = 0
  · exact ⟨0,by simp [hP],by simp⟩
  · have hDiv : c22ReducedExteriorFactor Z ∣ P := by
      change (Z.val.map fun r => Polynomial.X - Polynomial.C r).prod ∣ P
      exact (Multiset.prod_X_sub_C_dvd_iff_le_roots hP Z.val).mpr
        (Finset.val_le_iff_val_subset.mpr (c22_reduced_roots_subset P hP Z hZ))
    obtain ⟨Q,hQ⟩ := hDiv
    have hFactor : c22ReducedExteriorFactor Z ≠ 0 := by
      intro h
      exact hP (by rw [hQ,h,zero_mul])
    have hQne : Q ≠ 0 := by
      intro h
      exact hP (by rw [hQ,h,mul_zero])
    have hFactorDegree : (c22ReducedExteriorFactor Z).natDegree = Z.card :=
      Polynomial.natDegree_finsetProd_X_sub_C_eq_card Z (fun r : ZMod 11 => r)
    have hSum : Z.card+Q.natDegree ≤ d := by
      rw [hQ,Polynomial.natDegree_mul hFactor hQne,hFactorDegree] at hDegree
      exact hDegree
    exact ⟨Q,hQ,by omega⟩

/-- Exterior zeros contribute once; every other reduced zero is
literally a root of the quotient. No nonzero-row premise is needed. -/
theorem c22_reduced_exteriorFactor_exact_zero_count (d : ℕ) (w : ZMod 11 → ZMod 11)
    (hPoly : C22InReducedPolynomialSpace d w) (Z : Finset (ZMod 11)) (hZ : ∀ r ∈ Z, w r = 0) :
    ∃ Q : Polynomial (ZMod 11), Q.natDegree ≤ d-Z.card ∧
      (∀ r, w r = (c22ReducedExteriorFactor Z).eval r * Q.eval r) ∧
      (∀ r ∉ Z, w r = 0 ↔ Q.eval r = 0) ∧
      (c22ReducedZeroSites w).card = Z.card + ((Zᶜ).filter (fun r => Q.eval r = 0)).card := by
  obtain ⟨P,hDeg,hEval⟩ := hPoly
  obtain ⟨Q,hFact,hQdeg⟩ := c22_reduced_polynomial_divides_at_exterior P d hDeg Z
    (fun r hr => (hEval r).trans (hZ r hr))
  have hPoint (r : ZMod 11) : w r = (c22ReducedExteriorFactor Z).eval r * Q.eval r := by
    rw [← hEval r,hFact,Polynomial.eval_mul]
  have hOff (r : ZMod 11) (hr : r ∉ Z) : w r = 0 ↔ Q.eval r = 0 := by
    rw [hPoint r]
    exact ⟨fun h => (mul_eq_zero.mp h).resolve_left (c22_exteriorFactor_eval_ne_zero Z r hr),
      fun h => by rw [h,mul_zero]⟩
  have hUnion : c22ReducedZeroSites w = Z ∪ (Zᶜ).filter (fun r => Q.eval r = 0) := by
    ext r
    by_cases hr : r ∈ Z
    · simp [c22ReducedZeroSites,hr,hZ r hr]
    · simp [c22ReducedZeroSites,hr,hOff r hr]
  have hDisj : Disjoint Z ((Zᶜ).filter (fun r => Q.eval r = 0)) := by
    refine Finset.disjoint_left.mpr ?_
    intro r hr h
    exact (Finset.mem_compl.mp (Finset.mem_filter.mp h).1) hr
  refine ⟨Q,hQdeg,hPoint,hOff,?_⟩
  rw [hUnion,Finset.card_union_of_disjoint hDisj]

/-- Only a live reduced channel forces this degree/occupied-site floor. -/
theorem c22_reduced_nondead_channel_frequency_floor (e h : ℕ) (he : 0 < e) (hh : h ≤ 11)
    (w : ZMod 11 → ZMod 11) (hPoly : C22InReducedPolynomialSpace (e-1) w) (hLive : w ≠ 0)
    (Z : Finset (ZMod 11)) (hSize : Z.card = 11-h) (hZ : ∀ r ∈ Z, w r = 0) :
    Z.card ≤ e-1 ∧ 12 ≤ e+h := by
  have hSub : Z ⊆ c22ReducedZeroSites w :=
    fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ r,hZ r hr⟩
  have hCap := (Finset.card_le_card hSub).trans
      (c22_reduced_nonzero_zeroSites_card_le (e-1) w hPoly hLive)
  exact ⟨hCap,by omega⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
