module

public import ConductorDescent.Further.AtFortyFour.Fibres.Generator

/-!
# Affine permutations of the four fibres

Translations are unrestricted. The linear parts permute the three
nonzero points, fixing the involution in the cyclic case.
-/

public section

namespace ConductorDescent.FortyFour

/-- An index for the six permutations of the three nonzero fibre indices. -/
abbrev Direction := Fin 6

/-- The chosen permutation of the nonzero indices extended to fix zero. -/
@[expose]
def linear (a : Direction) : I → I :=
  match a with
  | 0 => ![0,1,2,3]
  | 1 => ![0,3,2,1]
  | 2 => ![0,2,1,3]
  | 3 => ![0,3,1,2]
  | 4 => ![0,1,3,2]
  | 5 => ![0,2,3,1]

/-- The linear part is admissible for this group, fixing the involution in the cyclic case. -/
abbrev Allowed (k : Bool) (a : Direction) := k = false ∨ a.val ≤ 1

/-- Apply the chosen linear part and then translate by `t` in the selected fibre group. -/
@[expose]
def permute (k : Bool) (t : I) (a : Direction) (c : I) : I :=
  plus k t (linear a c)

theorem affine_motion (k : Bool) (t : I) (a : Direction) (ha : Allowed k a) :
    Function.Bijective (permute k t a) ∧ Function.Bijective (linear a) ∧
    ∀ c d, plus k (permute k t a c) (linear a d) = permute k t a (plus k c d) := by
  revert k t a
  unfold Function.Bijective Function.Surjective Function.Injective
  decide +kernel

/-- Reindex the fibres affinely, using only the linear part for their displacements. -/
@[expose]
noncomputable def Chart.reorder {G : Type*} [CommGroup G] {k : Bool} (f : Chart k G)
    (t : I) (a : Direction) (ha : Allowed k a) : Chart k G :=
  let p := Equiv.ofBijective _ (affine_motion k t a ha).1
  let q := Equiv.ofBijective _ (affine_motion k t a ha).2.1
  ⟨(p.prodCongr (Equiv.refl J)).trans f.point,
    (q.prodCongr (Equiv.refl J)).trans f.lag, fun c d i j => by
      change f.point (permute k t a c, i) * f.lag (linear a d,j) =
        f.point (permute k t a (plus k c d), i+j)
      rw [f.move, (affine_motion k t a ha).2.2]⟩

end ConductorDescent.FortyFour
