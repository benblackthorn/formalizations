module

public import Order25OriginalProjectiveKernelSubspace
import Order25LinesEntries
import Order25UnionTranspose
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.SetTheory.Cardinal.Finite

/-! Show when the original columns enumerate the dual of the normalized row kernel. -/

public section

noncomputable section
namespace LegendrePairs.Order25.FifthCensus.ProjectiveRows

open GapData (F)
open GapPair.Projected.FourierRigidity.TableProjective (Moves ProjectiveWord Word)
open LegendrePairs.Order25.Lines
  (Bands Gram axis_card gram_bands normal normal_bands row_distinct table tone)
open _root_.Order25.RowIncidence.Physical (gram_flip)
open scoped BigOperators

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- Remove the anchored base row from every original row. -/
@[expose] def rowKernelDephased (e : Axis → Word) (i₀ : Axis) (i j : Axis) : F :=
  normal e i j - normal e i₀ j

/-- Evaluation at an original physical column of the normalized row-kernel subspace. -/
@[expose] def columnKernelEval (e : Axis → Word) (j : Axis) :
    Module.Dual F ↥(rowKernelSubspace e) where
  toFun v := v.val j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The anchor of the original columns reads the zero functional on every kernel vector. -/
theorem columnKernelEval_anchor (e : Axis → Word) : columnKernelEval e (0,0) = 0 := by
  apply LinearMap.ext
  intro v
  exact rowKernelVector_anchor e v

theorem columnKernelEval_of_hit (e : Axis → Word) (i₀ i : Axis)
    (v : rowKernelSubspace e)
    (hv : (rowKernelOrbitAt e i₀ v).val = normal e i) (j : Axis) :
    columnKernelEval e j v = rowKernelDephased e i₀ i j := by
  rw [rowKernelOrbitAt_value] at hv
  have h := congrFun hv j
  change normal e i₀ j + v.val j = normal e i j at h
  change v.val j = normal e i j - normal e i₀ j
  rw [← h]
  ring

private theorem anchoredRowBands {H : Square} (hB : butson H)
    {e : Axis → Word} (he : ReadsOriginal H e) (i₀ : Axis) :
    Bands (rowKernelDephased e i₀) := by
  have read : H = table e := by
    funext i j
    exact he i j
  have hg : Gram (table e) := by
    rw [← read]
    exact hB.2
  have hn := normal_bands ((gram_bands e).mp hg)
  intro i k hik
  calc
    (∑ j, tone (rowKernelDephased e i₀ i j - rowKernelDephased e i₀ k j)) =
        ∑ j, tone (normal e i j - normal e k j) := by
      apply Finset.sum_congr rfl
      intro j _
      apply congrArg tone
      unfold rowKernelDephased
      ring
    _ = 0 := hn i k hik

private theorem anchoredColumnBands {H : Square} (hB : butson H)
    {e : Axis → Word} (he : ReadsOriginal H e) (i₀ : Axis) :
    Bands (fun j i => rowKernelDephased e i₀ i j) := by
  have h := gram_flip ((gram_bands (rowKernelDephased e i₀)).mpr (anchoredRowBands hB he i₀))
  change Gram (table (fun j i => rowKernelDephased e i₀ i j)) at h
  exact (gram_bands _).mp h

/-- Equal evaluation functionals would give identical actual columns after the row anchoring. -/
theorem columnKernelEval_injective {H : Square} (hB : butson H)
    {e : Axis → Word} (he : ReadsOriginal H e)
    (hK : Nat.card {q : ProjectiveWord // Moves e q} = 25) (i₀ : Axis) :
    Function.Injective (columnKernelEval e) := by
  intro j k hjk
  apply row_distinct (anchoredColumnBands hB he i₀)
  intro i
  have onto := (rowKernelOrbitAt_bijective_of_card25 hB he hK i₀).2
  obtain ⟨v, hv⟩ := onto ⟨normal e i, ⟨i, rfl⟩⟩
  have hit : (rowKernelOrbitAt e i₀ v).val = normal e i := congrArg Subtype.val hv
  have hEval := congrArg (fun l : Module.Dual F ↥(rowKernelSubspace e) => l v) hjk
  exact (columnKernelEval_of_hit e i₀ i v hit j).symm.trans
    (hEval.trans (columnKernelEval_of_hit e i₀ i v hit k))

private theorem columnDual_card (e : Axis → Word)
    (hK : Nat.card {q : ProjectiveWord // Moves e q} = 25) :
    Nat.card (Module.Dual F ↥(rowKernelSubspace e)) = 25 := by
  calc
    Nat.card (Module.Dual F ↥(rowKernelSubspace e)) =
        Nat.card F ^ Module.finrank F (Module.Dual F ↥(rowKernelSubspace e)) :=
      Module.natCard_eq_pow_finrank
    _ = Nat.card F ^ Module.finrank F ↥(rowKernelSubspace e) := by
      rw [Subspace.dual_finrank_eq]
    _ = Nat.card ↥(rowKernelSubspace e) := Module.natCard_eq_pow_finrank.symm
    _ = Nat.card {q : ProjectiveWord // Moves e q} :=
      (Nat.card_congr (projectiveKernelEquiv e)).symm
    _ = 25 := hK

/-- The original columns enumerate every functional of the actual dual exactly once. -/
theorem columnKernelEval_bijective {H : Square} (hB : butson H)
    {e : Axis → Word} (he : ReadsOriginal H e)
    (hK : Nat.card {q : ProjectiveWord // Moves e q} = 25) (i₀ : Axis) :
    Function.Bijective (columnKernelEval e) := by
  have hc := columnDual_card e hK
  let : Finite (Module.Dual F ↥(rowKernelSubspace e)) :=
    Nat.finite_of_card_ne_zero (by rw [hc]; decide)
  refine (Nat.bijective_iff_injective_and_card (columnKernelEval e)).mpr
    ⟨columnKernelEval_injective hB he hK i₀, ?_⟩
  simpa only [hc, Nat.card_eq_fintype_card] using axis_card

end LegendrePairs.Order25.FifthCensus.ProjectiveRows
end
