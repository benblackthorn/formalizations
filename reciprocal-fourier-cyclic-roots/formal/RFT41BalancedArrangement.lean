module

public import RFT41FaceStatement
public import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Five labelled planes in complex three-space. The first three form a circuit.
The last two span a plane of forms containing the first form as well. -/

public section
noncomputable section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary.FiveForms
open Module

/-- The labelled forms x, y, x + y, z and z + x. -/
@[expose] def forms : Fin 5 → Dual ℂ (Fin 3 → ℂ) :=
  let p : Fin 3 → Dual ℂ (Fin 3 → ℂ) := fun i => LinearMap.proj i
  ![p 0, p 1, p 0 + p 1, p 2, p 2 + p 0]

/-- The three labels on the dependent plane. -/
@[expose] def triangle : Finset (Fin 5) := {0, 1, 2}

/-- The coefficients of x + y − (x + y) = 0. -/
@[expose] def coeff : Fin 5 → ℂ := ![1, 1, -1, 0, 0]

/-- The common zero of the circuit used in the normal calculation. -/
@[expose] def axis : Fin 3 → ℂ := ![0, 0, 1]

/-- A labelled form belongs to the span of any set containing its label. -/
theorem in_span {R : Finset (Fin 5)} {i : Fin 5} (hi : i ∈ R) :
    forms i ∈ spanRows forms R :=
  Submodule.subset_span ⟨i, hi, rfl⟩

/-- Every form takes a nonzero value on the all-ones vector. -/
theorem forms_ne_zero (i : Fin 5) : forms i ≠ 0 := by
  intro h
  have hz := LinearMap.congr_fun h (fun _ => 1)
  fin_cases i <;> norm_num [forms] at hz

/-- A point lying on just the indicated plane. -/
private def separator : Fin 5 → Fin 3 → ℂ :=
  ![![0, 1, 1], ![1, 0, 1], ![1, -1, 1], ![1, 1, 0], ![1, 1, -1]]

/-- The zero pattern on the five test points distinguishes the kernels. -/
theorem distinct_kernels : Function.Injective (fun i => LinearMap.ker (forms i)) := by
  have test (i j : Fin 5) : separator i ∈ LinearMap.ker (forms j) ↔ i = j := by
    rw [LinearMap.mem_ker]
    fin_cases i <;> fin_cases j <;> norm_num [forms, separator]
  intro i j h
  apply (test i j).mp
  exact (show LinearMap.ker (forms i) = LinearMap.ker (forms j) from h) ▸ (test i i).mpr rfl

/-- The three coordinates among the forms span the dual. -/
theorem spanning : spanRows forms Finset.univ = ⊤ := by
  apply Submodule.span_eq_top_of_ne_zero
  intro x hx
  by_contra no
  have vanish (i : Fin 5) : forms i x = 0 :=
    Classical.byContradiction fun ne => no ⟨_, ⟨i, Finset.mem_univ i, rfl⟩, ne⟩
  apply hx
  funext j
  fin_cases j
  · exact vanish 0
  · exact vanish 1
  · exact vanish 3

/-- The common zero lies on precisely the three indicated planes. -/
theorem axis_zero (i : Fin 5) : forms i axis = 0 ↔ i ∈ triangle := by
  fin_cases i <;> norm_num [forms, axis, triangle]

/-- Evaluation at the common zero certifies flatness. -/
theorem closed_triangle (i : Fin 5) (hi : forms i ∈ spanRows forms triangle) :
    i ∈ triangle := by
  have h : spanRows forms triangle ≤ LinearMap.ker (Dual.eval ℂ (Fin 3 → ℂ) axis) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    exact (axis_zero j).mpr hj
  exact (axis_zero i).mp (h hi)

/-- Adjoining z to the circuit supplies the missing dimension. -/
theorem triangle_rank :
    finrank ℂ (spanRows forms triangle) + 1 = finrank ℂ (Fin 3 → ℂ) := by
  let W := spanRows forms triangle
  let Z := Submodule.span ℂ ({forms 3} : Set (Dual ℂ (Fin 3 → ℂ)))
  have outside : forms 3 ∉ W := fun h => (show (3 : Fin 5) ∉ triangle by decide)
    (closed_triangle 3 h)
  have full : W ⊔ Z = ⊤ := by
    apply top_unique
    rw [← spanning]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, _, rfl⟩
    have left (k : Fin 5) (hk : k ∈ triangle) : forms k ∈ W ⊔ Z :=
      (show W ≤ W ⊔ Z from le_sup_left) (in_span hk)
    have right : forms 3 ∈ W ⊔ Z :=
      (show Z ≤ W ⊔ Z from le_sup_right) (Submodule.mem_span_singleton_self _)
    fin_cases i
    · exact left 0 (by decide)
    · exact left 1 (by decide)
    · exact left 2 (by decide)
    · exact right
    · exact (W ⊔ Z).add_mem right (left 0 (by decide))
  rw [← Submodule.finrank_sup_span_singleton outside, full, finrank_top,
    Subspace.dual_finrank_eq]

/-- Every coefficient on the circuit is nonzero. -/
theorem coeff_ne_zero (i : Fin 5) (hi : i ∈ triangle) : coeff i ≠ 0 := by
  fin_cases i <;> simp [coeff, triangle] at *

/-- The circuit and its normal use the same dependence. -/
theorem relation (x : Fin 3 → ℂ) : ∑ i ∈ triangle, coeff i * forms i x = 0 := by
  simp [triangle, forms, coeff]

/-- The dependence as an equality in the dual space. -/
theorem form_relation : ∑ i ∈ triangle, coeff i • forms i = 0 := by
  apply LinearMap.ext
  intro x
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.zero_apply] using relation x

/-- Deleting any one of the three labels leaves the same span. -/
private theorem erase_span (a : Fin 5) (ha : a ∈ triangle) :
    spanRows forms (triangle.erase a) = spanRows forms triangle := by
  let W := spanRows forms (triangle.erase a)
  have removed : forms a ∈ W := by
    apply (Submodule.smul_mem_iff W (coeff_ne_zero a ha)).mp
    have h := (Finset.sum_erase_add triangle (fun i => coeff i • forms i) ha).trans form_relation
    rw [eq_neg_of_add_eq_zero_right h]
    exact W.neg_mem (W.sum_mem fun i hi => W.smul_mem (coeff i) (in_span hi))
  refine le_antisymm (Submodule.span_mono (Set.image_mono ?_)) ?_
  · exact Finset.erase_subset a triangle
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    by_cases e : i = a
    · subst i
      exact removed
    · exact in_span (Finset.mem_erase.mpr ⟨e, hi⟩)

/-- The three labels form a minimally dependent set of rank two. -/
theorem triangle_circuit : circuit forms triangle := by
  refine ⟨triangle_rank, ?_, coeff, ⟨0, by decide, coeff_ne_zero 0 (by decide)⟩, relation⟩
  intro a ha
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  have image : Set.range (fun i : ↥(triangle.erase a) => forms i.val) =
      forms '' (↑(triangle.erase a) : Set (Fin 5)) := (Set.image_eq_range _ _).symm
  rw [Fintype.card_coe, Finset.card_erase_of_mem ha, Set.finrank, image]
  change triangle.card - 1 = finrank ℂ (spanRows forms (triangle.erase a))
  rw [erase_span a ha]
  have size : triangle.card = 3 := by decide
  have dim := triangle_rank
  rw [finrank_pi, Fintype.card_fin] at dim
  omega

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary.FiveForms
end
