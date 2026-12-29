module

public import BHT11SwapDensityStatement
import BHT11SwapLines
import BHT11SwapPermutation
import BHT1LiteralGram
import BHMainPlantBox
import BHC5RealRows
import BHC5RowFixed
import BHT11FifthNamed

public section

noncomputable section
namespace BHT11SwapDensity

open Butson.SheetMeasure Butson.TensorScale.Literal
open BHP3Rect.Numbered (rows)
open BHT11Amplify

open BHT11FifthGap.Explicit (full_rows)

private theorem test_rank {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {n : ℕ} (A B : Submodule ℂ V) (sub : B ≤ A) (test : V →ₗ[ℂ] (Fin n → ℂ))
    (zero : ∀ b ∈ B, test b = 0) (v : Fin n → V) (mem : ∀ j, v j ∈ A)
    (diag : ∀ i j, test (v i) j = if i = j then 1 else 0) :
    n ≤ Module.finrank ℂ A - Module.finrank ℂ B := by
  let T := test.comp A.subtype
  have onto : Function.Surjective T := by
    intro w
    refine ⟨∑ i, w i • (⟨v i, mem i⟩ : A), ?_⟩
    rw [map_sum]
    funext j
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    change (∑ i, w i * test (v i) j) = w j
    simp [diag]
  have le : Module.finrank ℂ B ≤ Module.finrank ℂ ↥(LinearMap.ker T) := by
    let f : B →ₗ[ℂ] ↥(LinearMap.ker T) :=
      (Submodule.inclusion sub).codRestrict _ (fun b => zero b b.property)
    have inj : Function.Injective f := by
      intro x y h
      exact Subtype.ext (congrArg (fun z : ↥(LinearMap.ker T) => z.val.val) h)
    exact LinearMap.finrank_le_finrank_of_injective inj
  have e := T.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at e
  omega

/-- The explicit swap-at-zero seed has the totient lower bound already at height one. -/
theorem initial {q : ℕ} [NeZero q] (hq : ¬ BHT11Levels.exceptional q)
    {ζ : ℂ} (hz : IsPrimitiveRoot ζ q) :
    q.totient * (q.totient - 3) ≤ gap (seed q ζ) := by
  obtain ⟨roots, had, _⟩ := seed_exact hz
  obtain ⟨e, move⟩ := frame_exists hz
  obtain ⟨_, _, _, act⟩ := model hz
  obtain ⟨g, _, hg⟩ := act 1
  have inj : Function.Injective (step (1 : (ZMod q)ˣ)) := by
    intro x y h
    rw [← hg x, h, hg]
  obtain ⟨u, n, size, p, v, once, first, last⟩ := Lines.separate hq inj
  let lift := e.trans (BHP3Rect.Stack.flatten (ZMod q × ZMod q) ℂ).symm
  have read (a : (ZMod q)ˣ) f :
      lift f ∈ rows (RingHom.id ℂ) (Cyclo.twist (seed q ζ) a) ↔ f ∘ step a = f := by
    rw [Physical.row_fixed (all_balanced hz roots (BHMain.Box.balanced had) a)]
    change (BHT1TensorStatement.direction (seed q ζ) a).mulVec (e f) = e f ↔ _
    rw [move, e.injective.eq_iff]
  let A := rows (RingHom.id ℂ) (seed q ζ)
  let B := Cyclo.stack q (seed q ζ)
  have sub : B ≤ A := by
    intro X h
    have b : X ∈ rows (RingHom.id ℂ) (Cyclo.twist (seed q ζ) (1 : (ZMod q)ˣ)) := h 1
    rwa [one_twist roots] at b
  let test : Matrix (ZMod q × ZMod q) (ZMod q × ZMod q) ℂ →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun X i => lift.symm X (p i) - lift.symm X (step u (p i))
      map_add' := by
        intro X Y
        funext i
        simp only [map_add, Pi.add_apply]
        abel
      map_smul' := by
        intro c X
        funext i
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub] }
  unfold gap rational
  rw [full_rows, full_rows, Cyclo.real_dimension, Cyclo.rational_dimension hz _ roots]
  refine size.trans (test_rank A B sub test ?_ (fun i => lift (v i)) ?_ ?_)
  · intro X h
    obtain ⟨f, rfl⟩ := lift.surjective X
    have hf := (read u f).mp (h u)
    funext i
    change lift.symm (lift f) (p i) - lift.symm (lift f) (step u (p i)) = 0
    rw [lift.symm_apply_apply]
    exact sub_eq_zero.mpr (congrFun hf (p i)).symm
  · intro i
    have h := (read 1 (v i)).mpr (funext (once i))
    rwa [one_twist roots] at h
  · intro i j
    change lift.symm (lift (v i)) (p j) - lift.symm (lift (v i)) (step u (p j)) = _
    rw [lift.symm_apply_apply, first, last, sub_zero]

end BHT11SwapDensity
end
