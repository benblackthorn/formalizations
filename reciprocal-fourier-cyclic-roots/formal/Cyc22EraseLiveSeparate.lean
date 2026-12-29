module

public import Cyc22EraseLiveOrbit
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
open scoped BigOperators Classical

theorem mark_at (L : Submodule ℤ ℂ) [Module.Finite ℤ L] {x : ℂ} (hx : x ∈ L)
    (no : ∀ y ∈ L, x ≠ (11 : ℤ) • y) :
    ∃ f : ℂ → Key, Mark L f ∧ f x ≠ 0 := by
  have torsion : Module.IsTorsionFree ℤ L := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro k m eqn
    have e := congrArg Subtype.val eqn
    change k • (m : ℂ) = 0 at e
    rw [zsmul_eq_mul] at e
    rcases mul_eq_zero.mp e with a | b
    · exact Or.inl (Int.cast_eq_zero.mp a)
    · exact Or.inr (Subtype.ext b)
  let : Module.Free ℤ L := Module.free_iff_isTorsionFree.mpr torsion
  let b := Module.Free.chooseBasis ℤ L
  let v : L := ⟨x,hx⟩
  have some_digit : ¬∀ i, ((b.repr v i : ℤ) : ZMod 11) = 0 := by
    intro all
    have divisible : ∀ i, ∃ d : ℤ, b.repr v i = 11 * d := by
      intro i
      have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (all i)
      change (11 : ℤ) ∣ b.repr v i at e
      exact e
    let d := fun i => Classical.choose (divisible i)
    let y : L := ∑ i, d i • b i
    have eqn : v = (11 : ℤ) • y := by
      calc
        _ = ∑ i, b.repr v i • b i := (b.sum_repr v).symm
        _ = _ := by
          dsimp only [y]
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [Classical.choose_spec (divisible i),mul_smul]
    exact no y y.property (congrArg Subtype.val eqn)
  obtain ⟨i,ne⟩ := not_forall.mp some_digit
  let g := b.coord i
  let f : ℂ → Key := fun y => if h : y ∈ L then ((g ⟨y,h⟩ : ℤ) : Key) else 0
  have at_mem {y : ℂ} (hy : y ∈ L) : f y = ((g ⟨y,hy⟩ : ℤ) : Key) := by
    simp only [f, dite_eq_left hy]
  refine ⟨f, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [at_mem (L.zero_mem)]
    change ((g 0 : ℤ) : Key) = 0
    rw [map_zero, Int.cast_zero]
  · intro y z hy hz
    rw [at_mem (L.add_mem hy hz), at_mem hy, at_mem hz]
    change ((g ((⟨y,hy⟩ : L) + (⟨z,hz⟩ : L)) : ℤ) : Key) = _
    rw [map_add, Int.cast_add]
  · intro d y hy
    rw [at_mem (L.smul_mem d hy), at_mem hy]
    change ((g (d • (⟨y,hy⟩ : L)) : ℤ) : Key) = _
    rw [map_smul, smul_eq_mul, Int.cast_mul]
  · rw [at_mem hx]
    exact ne

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
end
