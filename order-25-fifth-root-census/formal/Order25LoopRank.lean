module

public import Order25LoopBucket
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Module.Submodule.Equiv

/-! Compute the fixed-space ranks for the identity and the other directions. -/

public section

noncomputable section
namespace Order25.RowIncidence.Geometry.Loop
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact
-- Use the commutative ring structure on the phase field in all the linear maps.
attribute [local instance high] CommRing.toRing
open Offsets Module
open Cycles (v v_one)
open Reversal (plain)

variable (l : Line)

/-- Send a function modulo the two directions to the coinvariant class supported on fibre zero. -/
def projection : (W ⧸ Plane l) →ₗ[F] Bucket l :=
  (Plane l).liftQ (initial l) (by
    intro w hw
    rw [LinearMap.mem_ker]
    exact (vanishes l w).mpr hw)

theorem projection_mk (w : W) : projection l ((Plane l).mkQ w) = initial l w := by
  unfold projection
  rw [Submodule.mkQ_apply,Submodule.liftQ_apply]

/-- The coinvariants are anchored functions modulo the identity and initial direction. -/
def coinvariants : (W ⧸ Plane l) ≃ₗ[F] Bucket l := by
  apply LinearEquiv.ofBijective (projection l)
  constructor
  · intro x y h
    obtain ⟨u,rfl⟩ := (Plane l).mkQ_surjective x
    obtain ⟨w,rfl⟩ := (Plane l).mkQ_surjective y
    rw [projection_mk,projection_mk] at h
    rw [Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq,← vanishes,map_sub,h,sub_self]
  · intro x
    obtain ⟨w,rfl⟩ := onto l x
    exact ⟨(Plane l).mkQ w,projection_mk l w⟩

theorem held_rank : finrank F ↥(held l) + finrank F ↥(Plane l) = 4 := by
  have fixed_ker : held l = LinearMap.ker (delta l) := by
    apply Submodule.ext
    intro x
    rw [LinearMap.mem_ker]
    change turn l x = x ↔ turn l x - x = 0
    exact sub_eq_zero.symm
  have d : finrank F ↥(Diff l) + finrank F ↥(LinearMap.ker (delta l)) =
      finrank F (Space (path l)) := LinearMap.finrank_range_add_finrank_ker (delta l)
  have e : finrank F (Bucket l) + finrank F ↥(Diff l) = finrank F (Space (path l)) :=
    Submodule.finrank_quotient_add_finrank (Diff l)
  have h := Submodule.finrank_quotient_add_finrank (Plane l)
  rw [width,(coinvariants l).finrank_eq] at h
  rw [fixed_ker]
  omega

/-- For the identity direction, evaluation at one gives the single scalar in the span. -/
def oneAxis : F ≃ₗ[F] ↥(Plane plain) where
  toFun a := ⟨a • v plain,LinearMap.mem_range.mpr ⟨(a,0),by
    change a • v plain + (0:F) • v plain = a • v plain
    rw [zero_smul,add_zero]⟩⟩
  invFun w := w.val.val 1
  left_inv a := by
    change a*(v plain).val 1 = a
    rw [v_one,mul_one]
  right_inv w := by
    apply Subtype.ext
    change w.val.val 1 • v plain = w.val
    obtain ⟨⟨a,b⟩,h⟩ := LinearMap.mem_range.mp w.property
    change a • v plain + b • v plain = w.val at h
    rw [← h,← add_smul]
    change ((a+b)*(v plain).val 1) • v plain = _
    rw [v_one,mul_one]
  map_add' a b := Subtype.ext (add_smul a b (v plain))
  map_smul' a b := Subtype.ext (mul_smul a b (v plain))

theorem other_plane (h : l ≠ plain) : finrank F ↥(Plane l) = 2 := by
  have k : LinearMap.ker (axes l) = ⊥ := by
    apply Submodule.ext
    rintro ⟨a,b⟩
    rw [LinearMap.mem_ker,Submodule.mem_bot F]
    constructor
    · intro eq
      have readout (s : F) : a*s + b*l.val s = 0 :=
        congrArg (fun w : W => w.val s) eq
      have ha := readout 1
      rw [l.property.2,mul_one,mul_one] at ha
      have hb : b = 0 := by
        by_contra nz
        apply h
        apply Subtype.ext
        apply Equiv.ext
        intro s
        change l.val s = s
        apply mul_left_cancel₀ nz
        have t : a*s+b*l.val s = a*s+b*s := by
          rw [readout,← add_mul,ha,zero_mul]
        exact add_left_cancel t
      rw [hb,add_zero] at ha
      exact Prod.ext ha hb
    · intro z
      rw [z,map_zero]
  have d := LinearMap.finrank_range_add_finrank_ker (axes l)
  rw [k,finrank_bot,add_zero,finrank_prod,CommSemiring.finrank_self] at d
  exact d

theorem rank_plain : finrank F ↥(held plain) = 3 := by
  have h := held_rank plain
  rw [← oneAxis.finrank_eq,CommSemiring.finrank_self] at h
  omega

theorem rank_other (h : l ≠ plain) : finrank F ↥(held l) = 2 := by
  have t := held_rank l
  rw [other_plane l h] at t
  omega

end Order25.RowIncidence.Geometry.Loop
