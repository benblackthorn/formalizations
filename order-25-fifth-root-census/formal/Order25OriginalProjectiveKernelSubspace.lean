module

public import Order25PrintedProjectiveRowsSolution
public import Order25TableABCProjectiveKernels
import Order25LinesEntries
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Pi
import Mathlib.FieldTheory.Finiteness
import Mathlib.SetTheory.Cardinal.Finite

/-! Identify the orbit of an original row when the projective kernel has order 25. -/

public section

noncomputable section
namespace LegendrePairs.Order25.FifthCensus.ProjectiveRows

open GapData (F)
open GapPair.Projected.FourierRigidity (literalMoves)
open GapPair.Projected.FourierRigidity.TableProjective (Moves ProjectiveWord Word movesEquiv)
open LegendrePairs.Order25.Lines (axis_card normal)

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

private theorem moves_zero (e : Axis → Word) : literalMoves (normal e) 0 :=
  ⟨fun i => ⟨i, fun _ => by simp⟩, fun i => ⟨i, fun _ => by simp⟩⟩

private theorem moves_add (e : Axis → Word) {u v : Word}
    (hu : literalMoves (normal e) u) (hv : literalMoves (normal e) v) :
    literalMoves (normal e) (u + v) := by
  constructor
  · intro i
    obtain ⟨j, hij⟩ := hu.1 i
    obtain ⟨k, hjk⟩ := hv.1 j
    refine ⟨k, fun t => ?_⟩
    change normal e k t = normal e i t + (u t + v t)
    rw [hjk t, hij t, add_assoc]
  · intro k
    obtain ⟨j, hjk⟩ := hv.2 k
    obtain ⟨i, hij⟩ := hu.2 j
    refine ⟨i, fun t => ?_⟩
    change normal e k t = normal e i t + (u t + v t)
    rw [hjk t, hij t, add_assoc]

private theorem moves_nsmul (e : Axis → Word) {v : Word}
    (hv : literalMoves (normal e) v) (n : ℕ) : literalMoves (normal e) (n • v) := by
  induction n with
  | zero => simpa only [zero_nsmul] using moves_zero e
  | succ n ih => simpa only [succ_nsmul] using moves_add e ih hv

/-- The actual normalized stabilizer of the projective rows is an F₅-subspace. -/
@[expose] def rowKernelSubspace (e : Axis → Word) : Submodule F Word where
  carrier := {v | literalMoves (normal e) v}
  zero_mem' := by exact moves_zero e
  add_mem' := by exact moves_add e
  smul_mem' c v hv := by
    have h := moves_nsmul e hv c.val
    rw [← Nat.cast_smul_eq_nsmul F, ZMod.natCast_zmod_val] at h
    exact h

/-- This is the physical quotient stabilizer, not a replacement kernel. -/
def projectiveKernelEquiv (e : Axis → Word) :
    {q : ProjectiveWord // Moves e q} ≃ ↥(rowKernelSubspace e) :=
  movesEquiv e

theorem rowKernelVector_anchor (e : Axis → Word) (v : rowKernelSubspace e) :
    v.val (0,0) = 0 := by
  have hv : literalMoves (normal e) v.val := v.property
  obtain ⟨j, h⟩ := hv.1 (0,0)
  simpa only [normal, sub_self, zero_add] using (h (0,0)).symm

private def rowImage (e : Axis → Word) (i : Axis) : Set.range (normal e) :=
  ⟨normal e i, ⟨i, rfl⟩⟩

private theorem rowImage_surjective (e : Axis → Word) : Function.Surjective (rowImage e) := by
  intro w
  obtain ⟨i, hi⟩ := w.property
  exact ⟨i, Subtype.ext hi⟩

/-- Return the translated word in the row image without choosing an output row index. -/
@[expose] def rowKernelOrbitAt (e : Axis → Word) (i : Axis) (v : rowKernelSubspace e) :
    Set.range (normal e) :=
  ⟨normal e i + v.val, by
    have hv : literalMoves (normal e) v.val := v.property
    obtain ⟨j, hj⟩ := hv.1 i
    exact ⟨j, funext hj⟩⟩

theorem rowKernelOrbitAt_injective (e : Axis → Word) (i : Axis) :
    Function.Injective (rowKernelOrbitAt e i) := by
  intro u v h
  apply Subtype.ext
  funext t
  have he := congrFun (congrArg Subtype.val h) t
  change normal e i t + u.val t = normal e i t + v.val t at he
  exact add_left_cancel he

private theorem axis_natCard : Nat.card Axis = 25 := by
  simpa only [Nat.card_eq_fintype_card] using axis_card

theorem rowKernelSubspace_card_le (e : Axis → Word) : Nat.card ↥(rowKernelSubspace e) ≤ 25 := by
  let : Finite ↥(Set.range (normal e)) := Finite.of_surjective (rowImage e) (rowImage_surjective e)
  calc
    Nat.card ↥(rowKernelSubspace e) ≤ Nat.card ↥(Set.range (normal e)) :=
      Nat.card_le_card_of_injective (rowKernelOrbitAt e (0,0)) (rowKernelOrbitAt_injective e (0,0))
    _ ≤ Nat.card Axis := Nat.card_le_card_of_surjective (rowImage e) (rowImage_surjective e)
    _ = 25 := axis_natCard

theorem rowKernelSubspace_card_pow (e : Axis → Word) :
    Nat.card ↥(rowKernelSubspace e) = 5 ^ Module.finrank F ↥(rowKernelSubspace e) := by
  let : Finite ↥(Set.range (normal e)) := Finite.of_surjective (rowImage e) (rowImage_surjective e)
  let : Finite ↥(rowKernelSubspace e) :=
    Finite.of_injective (rowKernelOrbitAt e (0,0)) (rowKernelOrbitAt_injective e (0,0))
  let : Fintype ↥(rowKernelSubspace e) := Fintype.ofFinite _
  have h : Fintype.card ↥(rowKernelSubspace e) =
      Fintype.card F ^ Module.finrank F ↥(rowKernelSubspace e) :=
    Module.card_eq_pow_finrank
  simpa only [Nat.card_eq_fintype_card, ZMod.card] using h

/-- Divisibility for the literal projective kernel, without enumerating words or matrices. -/
theorem originalProjectiveKernel_card_dvd (e : Axis → Word) :
    Nat.card {q : ProjectiveWord // Moves e q} ∣ 25 := by
  let d := Module.finrank F ↥(rowKernelSubspace e)
  have hc : Nat.card ↥(rowKernelSubspace e) = 5 ^ d := rowKernelSubspace_card_pow e
  have hp : (5:ℕ) ^ d ≤ 5 ^ 2 := by
    rw [← hc]
    exact rowKernelSubspace_card_le e
  have hd := (Nat.pow_le_pow_iff_right (a := 5) (by decide)).mp hp
  rw [Nat.card_congr (projectiveKernelEquiv e), hc]
  exact Nat.pow_dvd_pow 5 hd

private theorem actualRowImage_card {H : Square} (hB : butson H)
    {e : Axis → Word} (he : ReadsOriginal H e) : Nat.card ↥(Set.range (normal e)) = 25 := by
  have inj : Function.Injective (rowImage e) := by
    intro i j h
    apply originalRowClass_injective hB he
    exact Quotient.sound (congrArg Subtype.val h)
  exact (Nat.card_eq_of_bijective (rowImage e) ⟨inj, rowImage_surjective e⟩).symm.trans axis_natCard

/-- In the order-25 case every original anchored row is in the orbit of any chosen row. -/
theorem rowKernelOrbitAt_bijective_of_card25 {H : Square} (hB : butson H)
    {e : Axis → Word} (he : ReadsOriginal H e)
    (hK : Nat.card {q : ProjectiveWord // Moves e q} = 25) (i : Axis) :
    Function.Bijective (rowKernelOrbitAt e i) := by
  let : Finite ↥(Set.range (normal e)) := Finite.of_surjective (rowImage e) (rowImage_surjective e)
  refine (Nat.bijective_iff_injective_and_card (rowKernelOrbitAt e i)).mpr
    ⟨rowKernelOrbitAt_injective e i, ?_⟩
  calc
    Nat.card ↥(rowKernelSubspace e) = Nat.card {q : ProjectiveWord // Moves e q} :=
      (Nat.card_congr (projectiveKernelEquiv e)).symm
    _ = 25 := hK
    _ = Nat.card ↥(Set.range (normal e)) := (actualRowImage_card hB he).symm

/-- Read the literal orbit word, without unfolding the implementation of the map. -/
theorem rowKernelOrbitAt_value (e : Axis → Word) (i : Axis) (v : rowKernelSubspace e) :
    (rowKernelOrbitAt e i v).val = normal e i + v.val := rfl

end LegendrePairs.Order25.FifthCensus.ProjectiveRows
end
