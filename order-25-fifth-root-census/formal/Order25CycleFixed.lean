module

public import Order25CycleGauge
public import Order25RowOffsets
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.Submodule.LinearMap

/-! Compare fixed classes with fixed vectors by averaging around a cycle. -/

public section

noncomputable section
namespace Order25.RowIncidence.Geometry.Cycles
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

section Lift
variable {A B : Type} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    (P : Submodule F A) (N : Submodule F B) (f : A →ₗ[F] B)


private def down (h : ∀ x, x ∈ P → f x ∈ N) : (A ⧸ P) →ₗ[F] (B ⧸ N) :=
  P.liftQ (N.mkQ.comp f) (by
    intro x hx
    rw [LinearMap.mem_ker,LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact h x hx)

private theorem down_mk (h : ∀ x, x ∈ P → f x ∈ N) (x : A) :
    down P N f h (P.mkQ x) = N.mkQ (f x) := by
  unfold down
  rw [Submodule.mkQ_apply, Submodule.liftQ_apply]; rfl

private theorem eq_class (x y : A) : P.mkQ x = P.mkQ y ↔ x-y ∈ P := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]

private theorem mean_four (x : A) : (4:F)⁻¹ • (x+x+x+x) = x := by
  have e : (4:F) • x = x+x+x+x := by
    rw [show (4:F) = 1+1+1+1 by decide, add_smul,add_smul,add_smul,one_smul]
  rw [← e, ← mul_smul, inv_mul_cancel₀ (by decide : (4:F) ≠ 0),one_smul]
end Lift

variable {ι : Type} (T : Chart ι) (c : F) (L : ι → Line)

/-- The quotient of anchored offsets for the directions repeated along each fibre cycle. -/
abbrev Target := Q (read (expand T c L))

/-- Pull back along the centered dilation of fibres and pass to the quotient by gauge. -/
@[expose]
def turn : Target T c L →ₗ[F] Target T c L :=
  Offsets.descend (expand T c L) (rekey T c) (fun _ h => stable T c L h)

/-- Repeat offsets along each cycle to map the reduced quotient into the full one. -/
def induce : CQ L →ₗ[F] Target T c L :=
  down (shortSpace L) (fullSpace T c L) (inflate T c) (fun x => (reflected T c L x).mpr)

theorem turn_mk (d : F → W) :
    turn T c L ((fullSpace T c L).mkQ d) = (fullSpace T c L).mkQ (rekey T c d) :=
  Offsets.descend_mk (expand T c L) (rekey T c) (fun _ h => stable T c L h) d

theorem induce_mk (d : ι → W) :
    induce T c L ((shortSpace L).mkQ d) = (fullSpace T c L).mkQ (inflate T c d) :=
  down_mk (shortSpace L) (fullSpace T c L) (inflate T c) (fun x => (reflected T c L x).mpr) d

/-- Classes of offsets invariant under the centered dilation of the fibre labels. -/
@[expose]
def Fixed : Submodule F (Target T c L) where
  carrier := {x | turn T c L x = x}
  zero_mem' := map_zero (turn T c L)
  add_mem' := by
    intro x y hx hy
    exact (map_add (turn T c L) x y).trans (congrArg₂ (·+·) hx hy)
  smul_mem' := by
    intro a x hx
    exact (map_smul (turn T c L) a x).trans (congrArg (fun z => a • z) hx)

theorem injective : Function.Injective (induce T c L) := by
  intro a b h
  obtain ⟨d,rfl⟩ := (shortSpace L).mkQ_surjective a
  obtain ⟨e,rfl⟩ := (shortSpace L).mkQ_surjective b
  rw [induce_mk,induce_mk,eq_class,← map_sub,reflected] at h
  exact (eq_class (shortSpace L) d e).mpr h

theorem invariant (x : CQ L) : induce T c L x ∈ Fixed T c L := by
  obtain ⟨d,rfl⟩ := (shortSpace L).mkQ_surjective x
  change turn T c L (induce T c L ((shortSpace L).mkQ d)) = induce T c L ((shortSpace L).mkQ d)
  have h : rekey T c (inflate T c d) = inflate T c d :=
    funext (expand_step T c d)
  rw [induce_mk,turn_mk,h]

/-- Average an offset with its first three pullbacks under the dilation to make it invariant. -/
def avg (d : F → W) : F → W :=
  (4:F)⁻¹ • (d + rekey T c d + rekey T c (rekey T c d) +
    rekey T c (rekey T c (rekey T c d)))

theorem avg_step (d : F → W) (k : F) : avg T c d (step T c k) = avg T c d k := by
  let u := step T c
  change (4:F)⁻¹ • (d (u k) + d (u (u k)) + d (u (u (u k))) + d (u (u (u (u k))))) =
    (4:F)⁻¹ • (d k + d (u k) + d (u (u k)) + d (u (u (u k))))
  rw [show u (u (u (u k))) = k from period T c k]
  congr 1
  ac_rfl

theorem avg_mk (x : ↥(Fixed T c L)) (d : F → W) (h : (fullSpace T c L).mkQ d = x.val) :
    (fullSpace T c L).mkQ (avg T c d) = x.val := by
  have hx : turn T c L x.val = x.val := x.property
  have iter (y : F → W) (hy : (fullSpace T c L).mkQ y = x.val) :
      (fullSpace T c L).mkQ (rekey T c y) = x.val := by
    rw [← turn_mk,hy,hx]
  have h₁ := iter _ h
  have h₂ := iter _ h₁
  have h₃ := iter _ h₂
  unfold avg
  rw [map_smul,map_add,map_add,map_add,h,h₁,h₂,h₃]
  exact mean_four x.val

/-- Linear comparison to the fixed subspace of the actual five-key quotient. -/
def comparison : CQ L ≃ₗ[F] ↥(Fixed T c L) := by
  let f := LinearMap.codRestrict (Fixed T c L) (induce T c L) (invariant T c L)
  apply LinearEquiv.ofBijective f
  constructor
  · intro x y h
    exact injective T c L (congrArg Subtype.val h)
  · intro x
    obtain ⟨d,hd⟩ := (fullSpace T c L).mkQ_surjective x.val
    let e := fun j => avg T c d (atKey T c j)
    have he : inflate T c e = avg T c d := recover T c (avg T c d) (avg_step T c d)
    refine ⟨(shortSpace L).mkQ e,?_⟩
    apply Subtype.ext
    change induce T c L ((shortSpace L).mkQ e) = x.val
    rw [induce_mk,he,avg_mk T c L x d hd]

end Order25.RowIncidence.Geometry.Cycles
