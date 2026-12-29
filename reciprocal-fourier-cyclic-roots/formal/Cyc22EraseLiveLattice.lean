module

public import Cyc22EraseLiveCentre
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Algebra.Module.Torsion.Free

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
open scoped BigOperators Classical

/-- Additivity and integer linearity of a residue-valued map on a lattice. -/
structure Mark (L : Submodule ℤ ℂ) (f : ℂ → Key) : Prop where
  zero : f 0 = 0
  add : ∀ {x y}, x ∈ L → y ∈ L → f (x+y) = f x + f y
  times : ∀ (d : ℤ) {x}, x ∈ L → f (d • x) = (d : Key) * f x

variable {L : Submodule ℤ ℂ} {f : ℂ → Key}

theorem Mark.sub (h : Mark L f) {x y : ℂ} (hx : x ∈ L) (hy : y ∈ L) :
    f (x-y) = f x - f y := by
  apply eq_sub_iff_add_eq.mpr
  rw [← h.add (L.sub_mem hx hy) hy, sub_add_cancel]

theorem mark_exists (L : Submodule ℤ ℂ) [Module.Finite ℤ L]
    {x : ℂ} (hx : x ∈ L) (nz : x ≠ 0) :
    ∃ f : ℂ → Key, Mark L f ∧ ∃ y ∈ L, f y ≠ 0 := by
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
  have exists_coord : ¬∀ i, b.coord i v = 0 := by
    intro dead
    exact nz (congrArg Subtype.val (b.forall_coord_eq_zero_iff.mp dead))
  obtain ⟨i,_⟩ := not_forall.mp exists_coord
  let g := b.coord i
  let f : ℂ → Key := fun y => if h : y ∈ L then ((g ⟨y,h⟩ : ℤ) : Key) else 0
  have at_mem {y : ℂ} (hy : y ∈ L) : f y = ((g ⟨y,hy⟩ : ℤ) : Key) := by
    simp only [f, dite_eq_left hy]
  refine ⟨f, ⟨?_, ?_, ?_⟩, (b i).val, (b i).property, ?_⟩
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
  · rw [at_mem (b i).property]
    change ((b.repr (b i) i : ℤ) : Key) ≠ 0
    rw [b.repr_self_apply, ite_eq_left rfl, Int.cast_one]
    decide

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
end
