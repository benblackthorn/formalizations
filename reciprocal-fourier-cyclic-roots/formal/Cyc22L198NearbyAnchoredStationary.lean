module

public import Cyc22L198CutSlots
public import Cyc22EraseLiveBillGenericInterface
import Cyc22L198MaskWave

public section

namespace RF.CyclicRootRoles.At22.Nearby
open scoped BigOperators
open Cyc22.LengthInterface (Transversality)
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread.Compare
noncomputable section

/-- The actual Palomar perturbation direction, not the chord from the
    central point to the anchor. Every original proper cut is charged. -/
theorem anchor_charged : charged Audit.anchorWeight := by
  classical
  refine ⟨Audit.anchor_ok.1, ?_⟩
  rintro r ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ _ _
  let S : Finset Mark := Finset.univ.filter (selected r)
  have pos : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  have proper : S ≠ Finset.univ := by
    intro e
    have hit : k ∈ S := e.symm ▸ Finset.mem_univ _
    exact hk (Finset.mem_filter.mp hit).2
  rw [← Finset.sum_filter]
  exact (Audit.discr_iff Audit.anchorWeight).mp Audit.anchor_ok.2 S pos proper

attribute [local irreducible] labels

/-- Admissible pivots and the original simple chart for each literal
    retained label, using the precise archived weight increment. -/
theorem anchor_chart_exists (tr : Transversality zeta) {r : Mask} (hr : r ∈ labels) :
    ∃ (i : G) (m : Mark) (z : Pair),
      atBoundary Audit.anchorWeight i m z ∧ reads z r ∧
        localUnitLength Audit.anchorWeight i m z := by
  classical
  have c : circuitPoint r := by
    simp only [labels, Finset.mem_filter] at hr
    exact hr.2
  obtain ⟨x, x_ne, zeros, _⟩ := c.2.2.1
  have hi : ∃ i : G, x i ≠ 0 := by
    by_cases h : ∃ i : G, x i ≠ 0
    · exact h
    exact False.elim (x_ne (funext (fun i => Classical.byContradiction (fun e => h ⟨i, e⟩))))
  obtain ⟨i, ix⟩ := hi
  have ioff : i ∉ r.1 := by
    intro inc
    exact ix ((Literal.time_form i x).symm.trans ((zeros (.inl i)).mpr inc))
  obtain ⟨m, minc⟩ := c.1.1
  obtain ⟨z, point, read, one⟩ := Literal.chart_exists tr anchor_charged r hr i ioff m minc
  exact ⟨i, m, z, point, read, one⟩

/-- Dependence of the actual normalized logarithmic coefficients is
    precisely vanishing on every ambient direction. -/
theorem dependence_iff_stationary (w : Weight) (x : Vec) :
    dependence (fun j => w j / form j x) ↔
      ∀ v : Vec, (∑ j : Mark, w j * (form j v / form j x)) = 0 := by
  classical
  have evaluate (v : Vec) :
      (∑ j : Mark, w j * (form j v / form j x)) =
        ∑ a : G, (∑ j : Mark, (w j / form j x) * coefficient j a) * v a := by
    calc
      _ = ∑ j : Mark, ∑ a : G, ((w j / form j x) * coefficient j a) * v a := by
        apply Finset.sum_congr rfl
        intro j _
        change w j * ((∑ a : G, coefficient j a * v a) / form j x) = _
        rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [div_eq_mul_inv]
        ac_rfl
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_mul]
  constructor
  · intro dep v
    rw [evaluate]
    exact Finset.sum_eq_zero fun a _ => by rw [dep a, zero_mul]
  intro station a
  let v : Vec := fun b => if b = a then 1 else 0
  specialize station v
  simpa [evaluate, v, mul_ite] using station

end
end RF.CyclicRootRoles.At22.Nearby
