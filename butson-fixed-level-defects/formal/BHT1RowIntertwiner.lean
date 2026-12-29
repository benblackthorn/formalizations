module

public import BHT1Regroup
public import BHC5RowFixed
public import Mathlib.Data.Matrix.Mul

public section

/- The conjugating map is an actual linear equivalence of labelled
   arrays. Its inverse is given on every entry, not just on a basis. -/
namespace Butson.TensorScale.Literal

open Butson.SheetMeasure
open BHP3Rect.Numbered (rows)
open Physical (Balanced vector row_fixed)
open Moments (tensor)
open Cyclo (twist)

variable {I J : Type} (e : I × I ≃ J) (r : ℕ)

/-- Reindex matrix entries as a vector on words of paired indices. -/
noncomputable def pack : Matrix (Fin r → I) (Fin r → I) ℂ ≃ₗ[ℂ]
    ((Fin r → J) → ℂ) where
  toFun Y t := vector Y ((zip e r).symm t)
  invFun w := Matrix.of fun i j => w (zip e r (i,j))
  left_inv Y := by
    apply Matrix.ext
    intro i j
    exact congrArg (vector Y) ((zip e r).symm_apply_apply (i,j))
  right_inv w := by
    funext t
    exact congrArg w ((zip e r).apply_symm_apply t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem unroll (Y : Matrix (Fin r → I) (Fin r → I) ℂ)
    (p : (Fin r → I) × (Fin r → I)) :
    pack e r Y (zip e r p) = vector Y p :=
  congrArg (vector Y) ((zip e r).symm_apply_apply p)

/-- Restrict the coordinate equivalence to solutions of the corresponding equations. -/
noncomputable def transfer
    (U : Submodule ℂ (Matrix (Fin r → I) (Fin r → I) ℂ))
    (V : Submodule ℂ ((Fin r → J) → ℂ))
    (eq : ∀ Y, Y ∈ U ↔ pack e r Y ∈ V) : U ≃ₗ[ℂ] V where
  toFun x := ⟨pack e r x.val,(eq x.val).mp x.property⟩
  invFun y := ⟨(pack e r).symm y.val,(eq ((pack e r).symm y.val)).mpr (by
    rw [(pack e r).apply_symm_apply]; exact y.property)⟩
  left_inv x := Subtype.ext ((pack e r).symm_apply_apply x.val)
  right_inv y := Subtype.ext ((pack e r).apply_symm_apply y.val)
  map_add' x y := Subtype.ext (map_add (pack e r) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (pack e r) c x.val)

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {H : Matrix I I ℂ} {q : ℕ} [NeZero q] {u : (ZMod q)ˣ} {M : Matrix J J ℂ}
  (read : ∀ x y, rectangle (twist H u) x y = M (e x) (e y))

include read in
omit [NeZero q] in
theorem operator_entry (x y : (Fin r → I) × (Fin r → I)) :
    rectangle (twist (tensor r H) u) x y = tensor r M (zip e r x) (zip e r y) := by
  rw [twist_tower,tensor_rectangle]
  exact Finset.prod_congr rfl fun t _ => read (x.1 t,x.2 t) (y.1 t,y.2 t)

include read in
omit [NeZero q] in
theorem ordered_sum (Y : Matrix (Fin r → I) (Fin r → I) ℂ)
    (x : (Fin r → I) × (Fin r → I)) :
    (tensor r M).mulVec (pack e r Y) (zip e r x) =
      (rectangle (twist (tensor r H) u)).mulVec (vector Y) x := by
  let f : (Fin r → J) → ℂ := fun y => tensor r M (zip e r x) y * pack e r Y y
  change (∑ y, f y) = ∑ y, rectangle (twist (tensor r H) u) x y * vector Y y
  rw [← (zip e r).sum_comp f]
  apply Finset.sum_congr rfl
  intro y _
  unfold f
  rw [operator_entry e r read,unroll]

include read in
omit [NeZero q] in
theorem row_letter [Nonempty I] (bal : Balanced (twist H u))
    (Y : Matrix (Fin r → I) (Fin r → I) ℂ) :
    Y ∈ rows (RingHom.id ℂ) (twist (tensor r H) u) ↔
      (tensor r M).mulVec (pack e r Y) = pack e r Y := by
  have h : Balanced (twist (tensor r H) u) := by
    rw [twist_tower]
    exact Physical.balanced_tensor bal r
  rw [row_fixed h]
  constructor
  · intro fixed
    funext t
    obtain ⟨x,rfl⟩ := (zip e r).surjective t
    rw [ordered_sum e r read,fixed,unroll]
  · intro fixed
    funext x
    rw [← ordered_sum e r read,fixed,unroll]

end Butson.TensorScale.Literal
