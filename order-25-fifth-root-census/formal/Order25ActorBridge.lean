module

public import Order25LinesFixedLinear
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Sum the weights of stable assignments and compute each weight by a fixed-space dimension
when the row permutation fixes zero. -/

public section

noncomputable section
namespace Order25.RowIncidence.Geometry.CountAct
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact
open Module Offsets
open scoped Classical
open LegendrePairs.Order25.Lines.Orbit (Gamma clock Stable mass fixed_stable mass_fixed)

/-- Count configurations modulo gauge fixed by the row permutation and affine fibre map. -/
abbrev score (g : Gamma) : ℕ :=
  LegendrePairs.Order25.FourByFour.fixed LegendrePairs.Order25.Lines.Orbit.act g
/-- Direction assignments preserved by a row permutation and an affine permutation of the fibres. -/
abbrev Chosen (g : Gamma) := {L : Labels // Stable g L}
/-- The affine fibre map of slope one and offset e. -/
abbrev translation (e : F) : Aff := (⟨1,one_ne_zero⟩,e)
/-- The row permutation that leaves every field element unchanged. -/
abbrev idle : Equiv.Perm F := Equiv.refl F

theorem clock_add (r : Equiv.Perm F) (e k : F) :
    clock (r,translation e) k = k+e := by
  change 1*k+e = k+e
  rw [one_mul]

theorem clock_idle (r : Equiv.Perm F) (k : F) :
    clock (r,translation 0) k = k := by
  rw [clock_add,add_zero]

theorem weight (A : Type) [AddCommGroup A] [Module F A] [Module.Finite F A] :
    Nat.card A = 5 ^ finrank F A := by
  let : Module.Free F A := Module.Free.of_divisionRing F A
  let coord : A ≃ (Fin (finrank F A) → F) := (Module.finBasis F A).equivFun.toEquiv
  rw [Nat.card_congr coord,Nat.card_eq_fintype_card,Fintype.card_fun,
    Fintype.card_fin,ZMod.card]

/-- No origin subtraction is skipped unless the representative fixes s=0. -/
theorem at_origin (g : Gamma) (L : Labels) (op : (F → W) →ₗ[F] (F → W))
    (ok : ∀ d, d ∈ Gauge L → op d ∈ Gauge L) (h₀ : g.1 0 = 0)
    (h : ∀ (d : F → W) (k s : F), (op d k).val s = (d (clock g k)).val (g.1 s)) :
    mass g L = 5 ^ finrank F ↥(fixed L (descend L op ok)) := by
  refine (mass_fixed g L op ok ?_).trans (weight _)
  intro d k s
  have z : (d (clock g k)).val 0 = 0 := (d (clock g k)).property
  rw [h₀,z,sub_zero]
  exact h d k s

/-- Keep each label assignment and replace its defining test by the equivalent stability test. -/
@[expose]
def labels (g : Gamma) (P : Labels → Prop) (h : ∀ L, P L ↔ Stable g L) :
    {L : Labels // P L} ≃ Chosen g where
  toFun L := ⟨L.val,(h L.val).mp L.property⟩
  invFun L := ⟨L.val,(h L.val).mpr L.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem via (g : Gamma) {ι : Type} [Fintype ι] (u : ι ≃ Chosen g)
    (f : ι → ℕ) (h : ∀ a, mass g (u a).val = f a) :
    score g = ∑ a, f a := by
  have e := Equiv.sum_comp u (fun y : Chosen g => mass g y.val)
  have he : (fun a => mass g (u a).val) = f := funext h
  exact ((fixed_stable g).trans e.symm).trans
    (congrArg (fun z : ι → ℕ => ∑ a, z a) he)

end Order25.RowIncidence.Geometry.CountAct
