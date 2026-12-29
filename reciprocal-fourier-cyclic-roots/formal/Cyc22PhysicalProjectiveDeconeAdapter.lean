module

public import Cyclic22TaggedShoreExchange
public import RFProtected_Legendre_Kary_Signed_ProjectiveDeconeData
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

/-! First actual order-22 decone receiver, using the existing positive literal Fourier tags, not
an isomorphic or signed-relabeled arrangement. This leaf merely names the actual decone and
critical quotient and reads back its original coefficients. It supplies no group character
reindex, denominator map, critical/spectral equivalence, simple-essential or unbalanced theorem,
boundary condition, length, census or replay. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton

/-- Complex primitive twenty-second root with its order certified. -/
abbrev C22ProjectiveRoot := {q : ℂ // IsPrimitiveRoot q 22}

/-- Complex coordinate vectors on the twenty-two physical sites. -/
abbrev C22ProjectivePoint := Fin 22 → ℂ
/-- Complex linear forms on the space of physical points. -/
abbrev C22ProjectiveForm := C22ProjectivePoint →ₗ[ℂ] ℂ

/-- Linear form obtained by summing the coordinate projections with tagged column weights. -/
def c22PhysicalForm (q : C22ProjectiveRoot) (i : FourierTag22) : C22ProjectiveForm :=
  ∑ a : Fin 22, taggedColumn22 q.val i a • (LinearMap.proj a : C22ProjectiveForm)

/-- Weight negative one on coordinates and positive one on Fourier columns. -/
@[expose] def c22PhysicalWeight : FourierTag22 → ℂ
  | .inl _ => -1
  | .inr _ => 1

/-- Physical projective arrangement deconed at the zeroth coordinate label. -/
@[expose] def c22PhysicalProjectiveDecone (q : C22ProjectiveRoot) :
    ProjectiveDeconeData (Fin 22) FourierTag22 where
  coordinate := 0
  infinity := Sum.inl 0
  form := c22PhysicalForm q
  weight := c22PhysicalWeight

theorem c22PhysicalForm_apply (q : C22ProjectiveRoot) (i : FourierTag22)
    (x : C22ProjectivePoint) :
    c22PhysicalForm q i x = ∑ a : Fin 22, taggedColumn22 q.val i a * x a := by
  change ((∑ a : Fin 22, taggedColumn22 q.val i a • (LinearMap.proj a : C22ProjectiveForm)) x) =
    ∑ a : Fin 22, (taggedColumn22 q.val i a • (LinearMap.proj a : C22ProjectiveForm)) x
  exact LinearMap.sum_apply Finset.univ
    (fun a : Fin 22 => taggedColumn22 q.val i a • (LinearMap.proj a : C22ProjectiveForm)) x

theorem c22PhysicalProjective_coefficient (q : C22ProjectiveRoot) (i : FourierTag22)
    (a : Fin 22) :
    (c22PhysicalProjectiveDecone q).coefficient i a = taggedColumn22 q.val i a := by
  change c22PhysicalForm q i (coordinateVector a) = taggedColumn22 q.val i a
  rw [c22PhysicalForm_apply]
  calc
    _ = taggedColumn22 q.val i a * coordinateVector a a := by
      refine Finset.sum_eq_single a ?_ ?_
      · intro b _ hne
        rw [coordinateVector_of_ne hne, mul_zero]
      · intro ha
        exact (ha (Finset.mem_univ a)).elim
    _ = _ := by rw [coordinateVector_same, mul_one]

theorem c22PhysicalProjective_coordinateCoefficient (q : C22ProjectiveRoot) (i a : Fin 22) :
    (c22PhysicalProjectiveDecone q).coefficient (.inl i) a = if a = i then 1 else 0 :=
  c22PhysicalProjective_coefficient q (.inl i) a

theorem c22PhysicalProjective_fourierCoefficient (q : C22ProjectiveRoot) (j a : Fin 22) :
    (c22PhysicalProjectiveDecone q).coefficient (.inr j) a = q.val ^ (j.val * a.val) := by
  rw [c22PhysicalProjective_coefficient]
  change q.val ^ (a.val * j.val) = q.val ^ (j.val * a.val)
  rw [Nat.mul_comm a.val j.val]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end

end
