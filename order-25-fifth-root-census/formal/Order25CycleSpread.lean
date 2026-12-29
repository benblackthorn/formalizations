module

public import Order25RowCounts
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Count uniform and mixed direction assignments by the direction on a distinguished cycle. -/

public section

noncomputable section
namespace Order25.RowIncidence.Geometry.Cycles
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact
open Module
open scoped Classical
variable {ι : Type}

/-- Regard a normalized direction as a function vanishing at zero. -/
@[expose]
def v (l : Line) : W := ⟨l.val, l.property.1⟩
theorem v_one (l : Line) : (v l).val 1 = 1 := l.property.2

/-- Scale each cycle direction by the scalar assigned to its cycle. -/
@[expose]
def lanes (L : ι → Line) : (ι → F) →ₗ[F] (ι → W) where
  toFun h j := h j • v (L j)
  map_add' x y := by funext j; exact add_smul (x j) (y j) (v (L j))
  map_smul' c x := by funext j; exact mul_smul c (x j) (v (L j))

/-- Subtract the chosen multiple of each cycle direction from a common anchored function. -/
@[expose]
def spread (L : ι → Line) : (W × (ι → F)) →ₗ[F] (ι → W) where
  toFun x j := x.1 - lanes L x.2 j
  map_add' x y := by
    funext j
    change x.1 + y.1 - lanes L (x.2+y.2) j =
      (x.1 - lanes L x.2 j) + (y.1 - lanes L y.2 j)
    rw [map_add,Pi.add_apply]
    apply Subtype.ext
    funext s
    change (x.1.val s + y.1.val s) - ((lanes L x.2 j).val s + (lanes L y.2 j).val s) =
      (x.1.val s - (lanes L x.2 j).val s) + (y.1.val s - (lanes L y.2 j).val s)
    ring
  map_smul' c x := by
    funext j
    change c • x.1 - lanes L (c • x.2) j = c • (x.1 - lanes L x.2 j)
    rw [map_smul, Pi.smul_apply,smul_sub]

/-- Reduced gauge data whose common function agrees with the prescribed multiple on every cycle. -/
abbrev K (L : ι → Line) := LinearMap.ker (spread L)
/-- Cycle offsets modulo a common anchored function and multiples of each cycle direction. -/
abbrev CQ (L : ι → Line) := (ι → W) ⧸ LinearMap.range (spread L)
/-- Every cycle carries the same direction as the distinguished cycle o. -/
def Same (L : ι → Line) (o : ι) : Prop := ∀ j, L j = L o

theorem condition (L : ι → Line) (x : W × (ι → F)) :
    x ∈ K L ↔ ∀ j, x.1 = x.2 j • v (L j) := by
  rw [K,LinearMap.mem_ker]
  constructor
  · intro h j
    exact sub_eq_zero.mp (congrFun h j)
  · intro h
    funext j
    exact sub_eq_zero.mpr (h j)

theorem shared {L : ι → Line} {x : W × (ι → F)} (hx : x ∈ K L) (j : ι) :
    x.1.val 1 = x.2 j := by
  have z := congrArg (fun a : W => a.val 1) ((condition L x).mp hx j)
  change x.1.val 1 = x.2 j * (v (L j)).val 1 at z
  rw [v_one,mul_one] at z
  exact z

private theorem on_ray {L : ι → Line} {x : W × (ι → F)} (hx : x ∈ K L)
    (j : ι) : x.1.val 1 • v (L j) = x.1 := by
  rw [shared hx j]
  exact ((condition L x).mp hx j).symm

/-- With one common direction, evaluation at one identifies the gauge kernel with the field. -/
def commonModel (L : ι → Line) (o : ι) (h : Same L o) : ↥(K L) ≃ₗ[F] F where
  toFun x := x.val.1.val 1
  invFun a := ⟨(a • v (L o),fun _ => a), (condition L _).mpr
    (fun j => by change a • v (L o) = a • v (L j); rw [h j])⟩
  left_inv x := by
    apply Subtype.ext
    exact Prod.ext (on_ray x.property o) (funext (shared x.property))
  right_inv a := by
    change a * (v (L o)).val 1 = a
    rw [v_one,mul_one]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem different (L : ι → Line) (o : ι) (h : ¬ Same L o) : K L = ⊥ := by
  apply Submodule.ext
  intro x
  rw [Submodule.mem_bot F]
  constructor
  · intro hx
    have vanish : x.1.val 1 = 0 := by
      by_contra ne
      apply h
      intro j
      apply Subtype.ext
      apply Equiv.ext
      intro s
      apply mul_left_cancel₀ ne
      exact congrArg (fun a : W => a.val s)
        ((on_ray hx j).trans (on_ray hx o).symm)
    have first := on_ray hx o
    rw [vanish,zero_smul] at first
    exact Prod.ext first.symm (funext fun j => (shared hx j).symm.trans vanish)
  · intro e
    rw [e]
    exact (K L).zero_mem

theorem compressed_rank [Fintype ι] (L : ι → Line) :
    finrank F (CQ L) + 4 = 3 * Fintype.card ι + finrank F ↥(K L) := by
  have a := LinearMap.finrank_range_add_finrank_ker (spread L)
  have b := Submodule.finrank_quotient_add_finrank (LinearMap.range (spread L))
  rw [finrank_prod,width,finrank_pi] at a
  have w : finrank F (ι → W) = Fintype.card ι * 4 := by
    rw [finrank_pi_fintype]
    simp only [width,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id]
  rw [w] at b
  unfold CQ K
  omega

theorem values [Fintype ι] (L : ι → Line) (o : ι) :
    (Same L o → finrank F (CQ L) = 3 * Fintype.card ι - 3) ∧
    (¬ Same L o → finrank F (CQ L) = 3 * Fintype.card ι - 4) := by
  have r := compressed_rank L
  constructor
  · intro h
    have t := (commonModel L o h).finrank_eq
    rw [CommSemiring.finrank_self] at t
    omega
  · intro h
    rw [different L o h,finrank_bot] at r
    omega

/-- Cycle assignments in which all directions agree with the one at o. -/
abbrev Uniform (o : ι) := {L : ι → Line // Same L o}
/-- Assignments having a direction different from that at o on some cycle. -/
abbrev Mixed (o : ι) := {L : ι → Line // ¬ Same L o}

/-- The direction on the distinguished cycle determines a uniform assignment. -/
def heads (o : ι) : Line ≃ Uniform o where
  toFun l := ⟨fun _ => l,fun _ => rfl⟩
  invFun L := L.val o
  left_inv _ := rfl
  right_inv L := Subtype.ext (funext fun j => (L.property j).symm)

theorem counts [Fintype ι] [DecidableEq ι] (o : ι) :
    Fintype.card (Uniform o) = 6 ∧
      Fintype.card (Mixed o) = 6 ^ Fintype.card ι - 6 := by
  have h : Fintype.card (Uniform o) = 6 := (Fintype.card_congr (heads o)).symm.trans sizes.2.2
  have m := Fintype.card_subtype_compl (fun L : ι → Line => Same L o)
  rw [Fintype.card_fun,sizes.2.2,h] at m
  exact ⟨h,m⟩

end Order25.RowIncidence.Geometry.Cycles
