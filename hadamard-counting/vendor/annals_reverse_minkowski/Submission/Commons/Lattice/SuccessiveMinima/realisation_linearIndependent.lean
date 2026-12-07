-- Modified for the Hadamard counting supplement to resolve Lean build warnings.
/- Modified for the Hadamard counting supplement. This file omits declarations
   outside the proof and verification closure. See the package's PROVENANCE.md. -/
-- Modified from the upstream source for Lean 4.36 module compatibility.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Submission.Commons.Lattice.SuccessiveMinima.Basic

@[expose] public section

/-!
# Integer basis expansion and real linear independence

An integer basis of a full-rank lattice expands each lattice vector in integer
coordinates. The same basis vectors form a real basis of the ambient space.
Passing from integer coordinates through rational coordinates to real coordinates
shows that integer-linearly independent lattice vectors are real-linearly independent.
-/

noncomputable section

open Set Filter Metric MeasureTheory Module BigOperators
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace Commons.Lattice.SuccessiveMinima

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
/-- Expansion of a lattice element in a `ℤ`-basis, pushed into the ambient space. -/
lemma basis_expansion_int (L : Submodule ℤ E) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℤ L) (x : L) :
    (x : E) = ∑ i : ι, (b.repr x) i • (b i : E) := by
  classical
  have hx : (x : E) = (b.repr.symm (b.repr x) : L) := by
    exact congrArg Subtype.val (show x = b.repr.symm (b.repr x) from
      (b.repr.symm_apply_apply x).symm)
  calc
    (x : E) = (b.repr.symm (b.repr x) : L) := hx
    _ = (Finsupp.linearCombination ℤ b (b.repr x) : L) := by
          rw [Module.Basis.repr_symm_apply (b := b)]
    _ = ∑ i : ι, (b.repr x) i • (b i : E) := by
          rw [Finsupp.linearCombination_apply]
          rw [Finsupp.sum_fintype (f := b.repr x) (g := fun i a => (a • b i : L))
            (by intro i; simp)]
          rw [Submodule.coe_sum]
          apply Finset.sum_congr rfl
          intro i hi
          simp

/-- A `ℤ`-linearly independent family of elements of a lattice is `ℝ`-linearly independent
(any `ℤ`-basis of the lattice is an `ℝ`-basis of the ambient space). -/
lemma linearIndependent_real_of_linearIndependent_int (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {ι : Type*} [Fintype ι] (f : ι → L)
    (h : LinearIndependent ℤ (fun j : ι => (f j : E))) :
    LinearIndependent ℝ (fun j : ι => (f j : E)) := by
  classical
  let : Module.Free ℤ L := ZLattice.module_free ℝ L
  let : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  let n : ℕ := Module.finrank ℤ L
  let b : Module.Basis (Fin n) ℤ L := Module.finBasis ℤ L
  let c : ι → Fin n → ℤ := fun j k => (b.repr (f j)) k
  have hc : LinearIndependent ℤ c := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : (∑ j : ι, g j • (f j : E)) = 0 := by
      calc
        (∑ j : ι, g j • (f j : E)) = ∑ j : ι, ∑ k : Fin n, (g j * (b.repr (f j)) k) • (b k : E) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [basis_expansion_int L b (f j)]
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          rw [smul_smul]
        _ = ∑ k : Fin n, ∑ j : ι, (g j * (b.repr (f j)) k) • (b k : E) := by
          rw [Finset.sum_comm]
        _ = ∑ k : Fin n, (∑ j : ι, g j * (b.repr (f j)) k) • (b k : E) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [← Finset.sum_smul]
        _ = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          have hgk : (∑ j : ι, g j * (b.repr (f j)) k) = 0 := by
            calc
              (∑ j : ι, g j * (b.repr (f j)) k) = ∑ j : ι, (g j • c j) k := by
                apply Finset.sum_congr rfl
                intro j hj
                simp [c, Pi.smul_apply]
              _ = 0 := by
                have hk0 := congrFun hg k
                rw [Finset.sum_apply] at hk0
                exact hk0
          simp [hgk]
    intro j
    exact (Fintype.linearIndependent_iff.mp h) g hsum j
  let cQ : ι → Fin n → ℚ := fun j k => (c j k : ℚ)
  have hfam : (fun i : ι => algebraMap ℤ ℚ ∘ c i) = cQ := by
    ext j k
    simp [cQ]
  have hq : LinearIndependent ℚ cQ := by
    have hq' := (linearIndependent_algebraMap_comp_iff (R := ℤ) (S := ℚ) (v := c)).mpr hc
    rwa [hfam] at hq'
  have hcR : LinearIndependent ℝ (fun j : ι => fun k : Fin n => ((cQ j k) : ℝ)) := by
    have hfam2 : (fun i : ι => algebraMap ℚ ℝ ∘ cQ i) =
        (fun j : ι => fun k : Fin n => ((cQ j k) : ℝ)) := by
      ext j k
      simp
    have h := (linearIndependent_algebraMap_comp_iff (R := ℚ) (S := ℝ) (v := cQ)).mpr hq
    rwa [hfam2] at h
  rw [Fintype.linearIndependent_iff]
  intro r hr
  have hcoef : ∀ k : Fin n, (∑ j : ι, r j * ((c j k : ℤ) : ℝ)) = 0 := by
    intro k
    have hbE : LinearIndependent ℝ (fun k : Fin n => (b k : E)) := by
      have hbE' : LinearIndependent ℝ (fun k : Fin n => (Module.Basis.ofZLatticeBasis ℝ L b) k) :=
        (Module.Basis.ofZLatticeBasis ℝ L b).linearIndependent
      simpa [Module.Basis.ofZLatticeBasis_apply] using hbE'
    have hrel : (∑ k0 : Fin n, (∑ j : ι, r j * ((c j k0 : ℤ) : ℝ)) • (b k0 : E)) = 0 := by
      calc
        (∑ k0 : Fin n, (∑ j : ι, r j * ((c j k0 : ℤ) : ℝ)) • (b k0 : E))
            = ∑ k0 : Fin n, ∑ j : ι, (r j * ((c j k0 : ℤ) : ℝ)) • (b k0 : E) := by
                apply Finset.sum_congr rfl
                intro k0 hk0
                rw [Finset.sum_smul]
        _ = ∑ j : ι, ∑ k0 : Fin n, (r j * ((c j k0 : ℤ) : ℝ)) • (b k0 : E) := by
                rw [Finset.sum_comm]
        _ = ∑ j : ι, r j • (f j : E) := by
                apply Finset.sum_congr rfl
                intro j hj
                calc
                  (∑ k0 : Fin n, (r j * ((c j k0 : ℤ) : ℝ)) • (b k0 : E))
                      = r j • (∑ k0 : Fin n, ((c j k0 : ℤ) : ℝ) • (b k0 : E)) := by
                          rw [Finset.smul_sum]
                          apply Finset.sum_congr rfl
                          intro k0 hk0
                          rw [mul_smul]
                  _ = r j • (f j : E) := by
                          have hz := basis_expansion_int L b (f j)
                          have hsums : (∑ k0 : Fin n, ((c j k0 : ℤ) : ℝ) • (b k0 : E)) =
                              (∑ i : Fin n, (b.repr (f j)) i • (b i : E)) := by
                            apply Finset.sum_congr rfl
                            intro k0 hk0
                            rw [Int.cast_smul_eq_zsmul ℝ (c j k0)]
                          calc
                            r j • (∑ k0 : Fin n, ((c j k0 : ℤ) : ℝ) • (b k0 : E))
                                = r j • (∑ i : Fin n, (b.repr (f j)) i • (b i : E)) := by rw [hsums]
                            _ = r j • (f j : E) := by rw [hz]
        _ = 0 := hr
    exact (Fintype.linearIndependent_iff.mp hbE)
      (fun k0 : Fin n => (∑ j : ι, r j * ((c j k0 : ℤ) : ℝ))) hrel k
  have hr0 : ∀ j : ι, r j = 0 := by
    have hh : (∑ j : ι, r j • (fun k : Fin n => ((cQ j k) : ℝ))) = 0 := by
      ext k
      have hk := hcoef k
      -- (∑ j, r j • (fun k => (cQ j k : ℝ))) k = ∑ j, r j * (cQ j k : ℝ) = ∑ r j * (c j k : ℝ)
      have hk0 : (∑ j : ι, r j * ((cQ j k) : ℝ)) = 0 := by
        simpa [cQ] using hk
      simpa [Pi.smul_apply, smul_eq_mul] using hk0
    exact (Fintype.linearIndependent_iff.mp hcR) r hh
  intro j
  exact hr0 j
