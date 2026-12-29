module

public import Order25OriginalProjectiveKernelDual
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Data.Fintype.Card

/-! Align any two nonzero translations in an order-25 row kernel by permuting rows and columns.
-/

public section

noncomputable section
namespace LegendrePairs.Order25.FifthCensus.ProjectiveRows

open GapData (F)
open GapPair.Projected.FourierRigidity.TableProjective (Moves ProjectiveWord Word)
open LegendrePairs.Order25.Lines (normal)

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

theorem rowKernel_finrank_two (e : Axis → Word)
    (hK : Nat.card {q : ProjectiveWord // Moves e q} = 25) :
    Module.finrank F ↥(rowKernelSubspace e) = 2 := by
  have hc : Nat.card ↥(rowKernelSubspace e) = 25 :=
    (Nat.card_congr (projectiveKernelEquiv e)).symm.trans hK
  have hp : (5:ℕ) ^ Module.finrank F ↥(rowKernelSubspace e) = 5 ^ 2 :=
    (rowKernelSubspace_card_pow e).symm.trans hc
  exact Nat.le_antisymm ((Nat.pow_le_pow_iff_right (a := 5) (by decide)).mp hp.le)
    ((Nat.pow_le_pow_iff_right (a := 5) (by decide)).mp hp.ge)

private theorem evaluation_nonzero_at {e : Axis → Word}
    {x : rowKernelSubspace e} (hx : x ≠ 0) : ∃ j, columnKernelEval e j x ≠ 0 := by
  classical
  by_contra h
  apply hx
  apply Subtype.ext
  funext j
  change x.val j = 0
  by_contra hj
  exact h ⟨j, hj⟩

private theorem evaluation_nonzero_on_two {e : Axis → Word}
    {g h : rowKernelSubspace e} (hg : g ≠ 0) (hh : h ≠ 0) :
    ∃ p : Module.Dual F ↥(rowKernelSubspace e), p g ≠ 0 ∧ p h ≠ 0 := by
  obtain ⟨j, hjg⟩ := evaluation_nonzero_at hg
  obtain ⟨k, hkh⟩ := evaluation_nonzero_at hh
  by_cases hjh : columnKernelEval e j h = 0
  · by_cases hkg : columnKernelEval e k g = 0
    · refine ⟨columnKernelEval e j + columnKernelEval e k, ?_, ?_⟩
      · simpa only [LinearMap.add_apply, hkg, add_zero] using hjg
      · simpa only [LinearMap.add_apply, hjh, zero_add] using hkh
    · exact ⟨columnKernelEval e k, hkg, hkh⟩
  · exact ⟨columnKernelEval e j, hjg, hjh⟩

/-- Align two nonzero vectors in the row kernel plane. -/
theorem rowKernelLinearEquiv_align {e : Axis → Word}
    (hK : Nat.card {q : ProjectiveWord // Moves e q} = 25)
    {g h : rowKernelSubspace e} (hg : g ≠ 0) (hh : h ≠ 0) :
    ∃ L : ↥(rowKernelSubspace e) ≃ₗ[F] ↥(rowKernelSubspace e), L g = h := by
  have hcard : Nat.card ↥(rowKernelSubspace e) = 25 :=
    (Nat.card_congr (projectiveKernelEquiv e)).symm.trans hK
  let : Finite ↥(rowKernelSubspace e) := Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  obtain ⟨p, hpg, hph⟩ := evaluation_nonzero_on_two hg hh
  let ψ : Module.Dual F ↥(rowKernelSubspace e) := (p g)⁻¹ • p
  have hψg : ψ g = 1 := by
    change (p g)⁻¹ * p g = 1
    exact inv_mul_cancel₀ hpg
  have hψh : ψ h ≠ 0 := by
    change (p g)⁻¹ * p h ≠ 0
    exact mul_ne_zero (inv_ne_zero hpg) hph
  let T : ↥(rowKernelSubspace e) →ₗ[F] ↥(rowKernelSubspace e) :=
    LinearMap.id + ψ.smulRight (h - g)
  have hT (x : rowKernelSubspace e) : T x = x + ψ x • (h - g) := by
    simp only [T, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smulRight_apply]
  have hEval (x : rowKernelSubspace e) : ψ (T x) = ψ x * ψ h := by
    rw [hT, map_add, map_smul, map_sub, hψg]
    change ψ x + ψ x * (ψ h - 1) = ψ x * ψ h
    ring
  have inj : Function.Injective T := by
    intro x y he
    have hv := congrArg ψ he
    rw [hEval x, hEval y] at hv
    have hs := mul_right_cancel₀ hψh hv
    rw [hT x, hT y, hs] at he
    exact add_right_cancel he
  refine ⟨LinearEquiv.ofBijective T ⟨inj, Finite.surjective_of_injective inj⟩, ?_⟩
  change T g = h
  rw [hT g, hψg, one_smul, add_comm g, sub_add_cancel]

/-- The column dual is transported by precomposition with the inverse row map. -/
def contragredient {e : Axis → Word}
    (L : ↥(rowKernelSubspace e) ≃ₗ[F] ↥(rowKernelSubspace e)) :
    Module.Dual F ↥(rowKernelSubspace e) ≃ₗ[F] Module.Dual F ↥(rowKernelSubspace e) :=
  L.arrowCongr (LinearEquiv.refl F F)

theorem contragredient_eval {e : Axis → Word}
    (L : ↥(rowKernelSubspace e) ≃ₗ[F] ↥(rowKernelSubspace e))
    (p : Module.Dual F ↥(rowKernelSubspace e)) (x : rowKernelSubspace e) :
    contragredient L p (L x) = p x := by
  simp [contragredient]

theorem originalKernelRowIndex {H : Square} (hB : butson H)
    {e : Axis → Word} (he : ReadsOriginal H e)
    (hK : Nat.card {q : ProjectiveWord // Moves e q} = 25) (i₀ : Axis) :
    ∃ r : Axis ≃ ↥(rowKernelSubspace e),
      ∀ i, (rowKernelOrbitAt e i₀ (r i)).val = normal e i := by
  let values : Axis → Set.range (normal e) := fun i => ⟨normal e i, ⟨i, rfl⟩⟩
  have values_inj : Function.Injective values := by
    intro i j h
    apply originalRowClass_injective hB he
    exact Quotient.sound (congrArg Subtype.val h)
  have values_surj : Function.Surjective values := by
    intro w
    obtain ⟨i, hi⟩ := w.property
    exact ⟨i, Subtype.ext hi⟩
  let a := Equiv.ofBijective values ⟨values_inj, values_surj⟩
  let b := Equiv.ofBijective (rowKernelOrbitAt e i₀)
    (rowKernelOrbitAt_bijective_of_card25 hB he hK i₀)
  refine ⟨a.trans b.symm, fun i => ?_⟩
  have eq : rowKernelOrbitAt e i₀ (b.symm (a i)) = a i := by
    simpa only [b, Equiv.ofBijective_apply] using b.apply_symm_apply (a i)
  exact congrArg Subtype.val eq

/-- The kernel alignment is realized by permutations of the two original shores. -/
theorem originalKernelGeneratorAlignment {H : Square} (hB : butson H)
    {e : Axis → Word} (he : ReadsOriginal H e)
    (hK : Nat.card {q : ProjectiveWord // Moves e q} = 25) (i₀ : Axis)
    {g h : rowKernelSubspace e} (hg : g ≠ 0) (hh : h ≠ 0) :
    ∃ (L : ↥(rowKernelSubspace e) ≃ₗ[F] ↥(rowKernelSubspace e))
      (r : Axis ≃ ↥(rowKernelSubspace e)) (R C : Equiv.Perm Axis),
      L g = h ∧
      (∀ i, (rowKernelOrbitAt e i₀ (r i)).val = normal e i) ∧
      (∀ i, r (R i) = L (r i)) ∧
      (∀ j, columnKernelEval e (C j) = contragredient L (columnKernelEval e j)) ∧
      (∀ i, L (r i + g) = r (R i) + h) ∧
      (∀ j, columnKernelEval e (C j) h = columnKernelEval e j g) ∧
      ∀ i j, rowKernelDephased e i₀ (R i) (C j) = rowKernelDephased e i₀ i j := by
  obtain ⟨L, hL⟩ := rowKernelLinearEquiv_align hK hg hh
  obtain ⟨r, hr⟩ := originalKernelRowIndex hB he hK i₀
  let cols := Equiv.ofBijective (columnKernelEval e) (columnKernelEval_bijective hB he hK i₀)
  let R : Equiv.Perm Axis := (r.trans L.toEquiv).trans r.symm
  let C : Equiv.Perm Axis := (cols.trans (contragredient L).toEquiv).trans cols.symm
  have hR (i : Axis) : r (R i) = L (r i) := by
    simp [R]
  have hC (j : Axis) : columnKernelEval e (C j) = contragredient L (columnKernelEval e j) := by
    have h := cols.apply_symm_apply (contragredient L (cols j))
    exact h
  refine ⟨L, r, R, C, hL, hr, hR, hC, ?_, ?_, ?_⟩
  · intro i
    rw [map_add, hL, hR i]
  · intro j
    rw [hC j, ← hL, contragredient_eval]
  · intro i j
    calc
      rowKernelDephased e i₀ (R i) (C j) = columnKernelEval e (C j) (r (R i)) :=
        (columnKernelEval_of_hit e i₀ (R i) (r (R i)) (hr (R i)) (C j)).symm
      _ = contragredient L (columnKernelEval e j) (L (r i)) := by rw [hR i, hC j]
      _ = columnKernelEval e j (r i) := contragredient_eval _ _ _
      _ = rowKernelDephased e i₀ i j := columnKernelEval_of_hit e i₀ i (r i) (hr i) j

end LegendrePairs.Order25.FifthCensus.ProjectiveRows
end
