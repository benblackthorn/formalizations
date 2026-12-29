module

public import Order25RowSupport
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Field.ZMod

/-! Compute the dimensions of the shear kernel and the phase quotient. -/

public section

noncomputable section
namespace Order25.RowIncidence.Geometry
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact
open Module

private def splitConst : (W × F) ≃ₗ[F] (F → F) where
  toFun x s := x.1.val s + x.2
  invFun f := (⟨fun s => f s - f 0, by change f 0 - f 0 = 0; exact sub_self _⟩, f 0)
  left_inv x := by
    have h : x.1.val 0 = 0 := x.1.property
    apply Prod.ext
    · apply Subtype.ext
      funext s
      change x.1.val s + x.2 - (x.1.val 0 + x.2) = x.1.val s
      rw [h,zero_add,add_sub_cancel_right]
    · change x.1.val 0 + x.2 = x.2
      rw [h,zero_add]
  right_inv f := by
    funext s
    exact sub_add_cancel (f s) (f 0)
  map_add' x y := by
    funext s
    change x.1.val s + y.1.val s + (x.2+y.2) = (x.1.val s + x.2) + (y.1.val s + y.2)
    ring
  map_smul' c x := by
    funext s
    change c*x.1.val s + c*x.2 = c*(x.1.val s + x.2)
    ring

theorem width : finrank F W = 4 := by
  have h := splitConst.finrank_eq
  rw [finrank_prod, CommSemiring.finrank_self, finrank_pi, ZMod.card] at h
  omega

private def lineData (π : Directions) (j a b : F) : Data :=
  ((⟨fun s => a * ray π j s, by
      change a * ray π j 0 = 0
      rw [ray_zero,mul_zero]⟩,
    ⟨fun s => b * ray π j s, by
      change b * ray π j 0 = 0
      rw [ray_zero,mul_zero]⟩),
    fun k => a + k*b)

private theorem line_mem (π : Directions) (j a b : F)
    (h : ∀ k : F, a + k*b ≠ 0 → ray π k = ray π j) :
    lineData π j a b ∈ E π := by
  apply (member π _).mpr
  intro k s
  change a*ray π j s + k*(b*ray π j s) = (a+k*b)*ray π k s
  rw [show a*ray π j s + k*(b*ray π j s) = (a+k*b)*ray π j s by ring]
  by_cases z : a+k*b = 0
  · rw [z, zero_mul, zero_mul]
  · rw [h k z]

/-- For a common direction the values f(1) and g(1) parametrize the shear kernel. -/
def constantModel (π : Directions) (h : Common π) : ↥(E π) ≃ₗ[F] (F × F) where
  toFun x := (x.val.1.1.val 1,x.val.1.2.val 1)
  invFun y := ⟨lineData π 0 y.1 y.2, line_mem π 0 y.1 y.2
    (fun k _ => (constant_iff π).mpr h k)⟩
  left_inv x := by
    apply Subtype.ext
    refine by_label (line_mem π 0 (x.val.1.1.val 1) (x.val.1.2.val 1)
        (fun k _ => (constant_iff π).mpr h k)) x.property ?_
    intro k
    exact (label x.property k).symm
  right_inv y := by
    change (y.1 * ray π 0 1, y.2 * ray π 0 1) = y
    rw [ray_one, mul_one, mul_one]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- With one exceptional fibre, g(1) determines the entire shear kernel element. -/
def exceptionModel (π : Directions) (o j : F) (ne : ray π o ≠ ray π j)
    (rest : ∀ k : F, k ≠ o → ray π k = ray π j) : ↥(E π) ≃ₗ[F] F where
  toFun x := x.val.1.2.val 1
  invFun b := ⟨lineData π j (-o*b) b, line_mem π j (-o*b) b
    (fun k hk => rest k fun eq => hk (by rw [eq]; ring))⟩
  left_inv x := by
    apply Subtype.ext
    have t := exception_zero x.property ne rest
    rw [label x.property] at t
    have ht : x.val.1.1.val 1 = -o*x.val.1.2.val 1 := by
      calc
        _ = x.val.1.1.val 1 + o*x.val.1.2.val 1 - o*x.val.1.2.val 1 := by ring
        _ = _ := by rw [t]; ring
    refine by_label (line_mem π j (-o*x.val.1.2.val 1) (x.val.1.2.val 1)
      (fun k hk => rest k fun eq => hk (by rw [eq]; ring))) x.property ?_
    intro k
    change -o*x.val.1.2.val 1 + k*x.val.1.2.val 1 = x.val.2 k
    rw [label x.property k, ht]
  right_inv b := by
    change b * ray π j 1 = b
    rw [ray_one,mul_one]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shear_kernel_eq_bot (π : Directions) (hc : ¬ Common π) (hs : ¬ Single π) :
    E π = ⊥ := by
  apply Submodule.ext
  intro x
  constructor
  · intro hx
    have gone (k : F) : x.2 k = 0 := by
      by_contra h
      exact (support hx k h).elim hc hs
    exact (Submodule.mem_bot F).mpr (by_label hx (E π).zero_mem gone)
  · intro hb
    rw [(Submodule.mem_bot F).mp hb]
    exact (E π).zero_mem

/-- Phase offsets anchored at zero on each fibre, modulo changes induced by the shear map. -/
abbrev Q (π : Directions) := (F → W) ⧸ LinearMap.range (shear π)

theorem offset_rank (π : Directions) :
    finrank F (Q π) = 7 + finrank F ↥(E π) := by
  have dom : finrank F Data = 13 := by
    unfold Data
    rw [finrank_prod,finrank_prod,width,finrank_pi,ZMod.card]
  have cod : finrank F (F → W) = 20 := by
    rw [finrank_pi_fintype]
    simp [width, show Fintype.card F = 5 from ZMod.card 5]
  have k := LinearMap.finrank_range_add_finrank_ker (shear π)
  have q := Submodule.finrank_quotient_add_finrank (LinearMap.range (shear π))
  rw [dom] at k
  rw [cod] at q
  unfold Q E
  omega

theorem dimensions (π : Directions) :
    (Common π → finrank F ↥(E π) = 2 ∧ finrank F (Q π) = 9) ∧
    (Single π → finrank F ↥(E π) = 1 ∧ finrank F (Q π) = 8) ∧
    (¬ Common π → ¬ Single π → finrank F ↥(E π) = 0 ∧ finrank F (Q π) = 7) := by
  refine ⟨?_,?_,?_⟩
  · intro h
    have d := (constantModel π h).finrank_eq
    rw [finrank_prod,CommSemiring.finrank_self] at d
    exact ⟨d,by rw [offset_rank, d]⟩
  · rintro ⟨o,j,ne,rest⟩
    have d := (exceptionModel π o j ne rest).finrank_eq
    rw [CommSemiring.finrank_self] at d
    exact ⟨d,by rw [offset_rank, d]⟩
  · intro hc hs
    have d : finrank F ↥(E π) = 0 := by rw [shear_kernel_eq_bot π hc hs, finrank_bot]
    exact ⟨d,by rw [offset_rank, d]⟩

end Order25.RowIncidence.Geometry
