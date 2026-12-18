module

public import ConductorDescent.Statements.HeightData
import ConductorDescent.Boundary.Roots
import ConductorDescent.Interval.Normalization

/-!
# Vanishing sums at each height

With `CycleHeights`, each of the four slots in the completed row
contains every pth root once.
A corrected list can have many occurrences at the same height difference.
In each case summation over the roots comes before multiplication by the phase.
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u

/-- The full cycle at unit phase has zero sum. -/
theorem roots_sum {p : ℕ} (hp : 1 < p) [Fintype ↥(roots p)] :
    ∑ z : ↥(roots p), z.val = 0 := by
  let : NeZero p := ⟨by omega⟩
  have h := root_primitive p (by omega)
  have eq : (∑ z : ↥(roots p), z.val) = ∑ j ∈ Finset.range p, root p ^ j := by
    symm
    apply Finset.sum_bij (fun i _ => (⟨root p ^ i, letter_pow h.pow_eq_one⟩ : ↥(roots p)))
    · exact fun _ _ => Finset.mem_univ _
    · intro i hi j hj e
      exact h.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
        (congrArg Subtype.val e)
    · rintro ⟨z, hz⟩ _
      obtain ⟨i, hi, he⟩ := h.eq_pow_of_pow_eq_one hz
      exact ⟨i, Finset.mem_range.mpr hi, Subtype.ext he⟩
    · exact fun _ _ => rfl
  exact eq.trans (h.geom_sum_eq_zero hp)

/-- Multiply each cycle by its assigned power. The added occurrence remains one. -/
theorem cycle_sum {G : Type u} [Fintype G] {p : ℕ} (hp : 1 < p)
    {W : G → ℂ} {u : G → ℤ} {a : Fin 3 → ℤ} (h : CycleHeights p W u a) (z : ℂ) :
    rowSum (fun x => W x * z ^ u x) = -1 := by
  let : Fintype ↥(roots p) :=
    (Set.finite_of_encard_eq_coe (encard_roots (by omega : 0 < p))).fintype
  obtain ⟨e, _, he⟩ := h
  let f (i : Option G) := completedRow W i * z ^ i.elim 0 u
  have hz : (∑ i, f i) = 0 := by
    rw [← e.sum_comp f, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun i _ => ?_
    have eq (w : ↥(roots p)) : f (e (i, w)) = w.val * z ^ i.elim 0 a :=
      congrArg₂ (fun v : ℂ => fun d : ℤ => v * z ^ d) (he i w).1 (he i w).2
    simp only [eq, ← Finset.sum_mul, roots_sum hp, zero_mul]
  rw [Fintype.sum_option] at hz
  simpa [f, completedRow, rowSum, eq_neg_iff_add_eq_zero, add_comm] using hz

theorem uniform_sum {I : Type u} {p : ℕ} (hp : 1 < p)
    (S : Finset I) {W : I → ℂ} (hW : IsRow p W)
    (h : ∀ w ∈ roots p, ∀ v ∈ roots p,
      (S.filter (fun i => W i = w)).card = (S.filter (fun i => W i = v)).card) :
    ∑ i ∈ S, W i = 0 := by
  let : Fintype ↥(roots p) :=
    (Set.finite_of_encard_eq_coe (encard_roots (by omega : 0 < p))).fintype
  let g : I → ↥(roots p) := fun i => ⟨W i, hW i⟩
  let N := (S.filter (fun i => W i = 1)).card
  have summand (w : ↥(roots p)) : (∑ i ∈ S with g i = w, W i) = N • w.val := by
    have eq : S.filter (fun i => g i = w) = S.filter (fun i => W i = w.val) := by
      ext i
      simp [Subtype.ext_iff, g]
    rw [eq]
    calc
      _ = ∑ _i ∈ S with W _i = w.val, w.val :=
        Finset.sum_congr rfl fun _ hi => (Finset.mem_filter.mp hi).2
      _ = N • w.val := by rw [Finset.sum_const, h _ w.2 1 (show (1 : ℂ) ^ p = 1 from one_pow p)]
  rw [← Finset.sum_fiberwise S g W]
  simp only [summand, nsmul_eq_mul, ← Finset.mul_sum, roots_sum hp, mul_zero]

/-- If the counts agree within each difference, the sum with the corresponding
powers vanishes for every nonzero parameter, and even at zero under total powers. -/
theorem weighted_sum {I : Type u} [Fintype I] {p : ℕ} (hp : 1 < p)
    {W : I → ℂ} (hW : IsRow p W) (u : I → ℤ)
    (h : ∀ d : ℤ, ∀ w ∈ roots p, ∀ v ∈ roots p,
      (Finset.univ.filter (fun i => u i = d ∧ W i = w)).card =
      (Finset.univ.filter (fun i => u i = d ∧ W i = v)).card) (z : ℂ) :
    ∑ i, W i * z ^ u i = 0 := by
  have maps : ∀ i ∈ (Finset.univ : Finset I), u i ∈ Finset.univ.image u :=
    fun i hi => Finset.mem_image_of_mem _ hi
  rw [← Finset.sum_fiberwise_of_maps_to maps]
  refine Finset.sum_eq_zero fun d _ => ?_
  let S := Finset.univ.filter (fun i => u i = d)
  have hz : ∑ i ∈ S, W i = 0 := by
    refine uniform_sum hp S hW ?_
    simpa only [S, Finset.filter_filter] using h d
  calc
    _ = ∑ i ∈ S, W i * z ^ d := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [show u i = d from (Finset.mem_filter.mp hi).2]
    _ = 0 := by rw [← Finset.sum_mul, hz, zero_mul]

end ConductorDescent.Interval
