module

public import Cyc22EraseSegreAnnihilate
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Finiteness.Prod

public section

/- The interior is compared over commutative ℂ-algebras, not only points. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior
open scoped BigOperators Classical

variable {q : ℂ} {d : Plane}

/-- Linear map combining restriction to the critical chart and evaluation at all marks. -/
@[expose] def jointRead (d : Plane) (q : ℂ) (r : d.Special q →ₐ[ℂ] Critical q central)
    (pts : ↥(roster q) → d.Special q →ₐ[ℂ] ℂ) :
    d.Special q →ₗ[ℂ] Critical q central × (↥(roster q) → ℂ) where
  toFun x := (r x,fun k => pts k x)
  map_add' x y := Prod.ext (map_add r x y) (funext fun k => map_add (pts k) x y)
  map_smul' b x := Prod.ext (map_smul r b x) (funext fun k => map_smul (pts k) b x)

theorem joint_injective (hq : IsPrimitiveRoot q 22) (rad : Transversality q)
    (k₀ : ↥(roster q)) {r : d.Special q →ₐ[ℂ] Critical q central}
    (loc : Principal r (d.common q))
    (pts : ↥(roster q) → d.Special q →ₐ[ℂ] ℂ)
    (marked : ∀ k, SegreRead (d.F q) k (pts k)) :
    Function.Injective (jointRead d q r pts) := by
  intro x y eqn
  have first : r x = r y := congrArg Prod.fst eqn
  have second (k : ↥(roster q)) : pts k x = pts k y :=
    congrFun (congrArg Prod.snd eqn) k
  apply sub_eq_zero.mp
  by_contra nx
  have killed := loc.clear (x-y) (by rw [map_sub,first,sub_self])
  obtain ⟨k,bad⟩ := detect (d := d) hq rad k₀ pts marked (x-y) nx killed
  exact bad (by rw [map_sub,second,sub_self])

theorem finite_exposed (hq : IsPrimitiveRoot q 22) (rad : Transversality q)
    (k₀ : ↥(roster q)) (dir : d.charged q) (lit : d.visible q)
    (ex : exposed d q) : Module.Finite ℂ (d.Special q) := by
  let : Module.Finite ℂ (Critical q central) := finite_critical hq rad k₀
  obtain ⟨r,loc,_⟩ := (interior_iff d hq).mpr ex
  have images := all_images (d := d) hq rad dir lit
  let pts := fun k => Classical.choose (images k)
  have marked (k) : SegreRead (d.F q) k (pts k) := Classical.choose_spec (images k)
  exact FiniteDimensional.of_injective (jointRead d q r pts)
    (joint_injective (d := d) (r := r) hq rad k₀ loc pts marked)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior
end
