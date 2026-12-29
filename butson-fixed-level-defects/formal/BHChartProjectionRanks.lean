module

public import BHChartProjectionOpeningStatement

import BHChartProjectionDecode
import BHChartProjectionVectors
import BHChartProjectionCoordinates

public section

noncomputable section

namespace BHChartProjection

private theorem zero_from_coords (X : Matrix (Fin 6) (Fin 6) ℝ) (h : X ∈ tangent)
    (z : ∀ j, X (selected j).1 (selected j).2 = 0) : X = 0 := by
  have e : coordinates ⟨X,h⟩ = coordinates 0 := by
    rw [map_zero]
    exact funext z
  exact congrArg Subtype.val (coordinates_bijective.1 e)

private theorem zero_from_decode (keep) (x : Bool × Positions keep → ℚ)
    (e : decode keep x = 0) : x = 0 := by
  apply decode_injective keep
  rw [e]
  ext i j
  simp [decode, value]

/- Deleting the four coordinates leaves a trivial kernel in both rational components. -/
theorem reduced_rank : doubled.rank = 42 := by
  have omitted : ∀ j, kept (selected j) = false := by decide +kernel
  have inj : Function.Injective doubled.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    apply zero_from_decode kept
    apply zero_from_coords
    · apply (mem_tangent _).mpr
      exact ⟨(doubled_iff kept x).mp hx,
        fun i => by simp [decode, kept], fun j => by simp [decode, kept]⟩
    · intro j
      simp [decode, omitted]
  rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj inj,
    Module.finrank_fintype_fun_eq_card]
  decide +kernel

private abbrev fullKernel := LinearMap.ker (doubledOn interior).mulVecLin

private def site (j : Fin 4) : Positions interior :=
  ⟨selected j, (show ∀ i, interior (selected i) = true by decide +kernel) j⟩

private def readPair : ↥fullKernel →ₗ[ℚ] (Bool × Fin 4 → ℚ) where
  toFun x p := x.val (p.1, site p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem read_inj : Function.Injective readPair := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  apply Subtype.ext
  apply zero_from_decode interior
  apply zero_from_coords
  · apply (mem_tangent _).mpr
    exact ⟨(doubled_iff interior x.val).mp x.property,
      fun i => by simp [decode, interior], fun j => by simp [decode, interior]⟩
  · intro j
    have e (b : Bool) : x.val (b,site j) = 0 := congrFun hx (b,j)
    exact (decode_on interior x.val (site j)).trans (by simp [e, value])

/- Lift the four arrays and their √2 multiples into the full doubled kernel. -/
private def liftPair (b : Bool) (g : Fin 4) (p : Bool × Positions interior) : ℚ :=
  let i := p.2.val.1
  let j := p.2.val.2
  if b then (if p.1 then data false g i j else 2 * (data true g i j : ℚ))
  else data p.1 g i j

private theorem lift_eval (b : Bool) (g : Fin 4) :
    decode interior (liftPair b g) = (if b then Real.sqrt 2 else 1) • vector g := by
  ext i j
  by_cases hi : i = 0
  · subst i
    simp [decode, interior, (vector_tangent g).2.2]
  by_cases hj : j = 0
  · subst j
    simp [decode, interior, (vector_tangent g).2.1]
  cases b <;> simp [decode, interior, hi, hj, value, liftPair, vector]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem lift_mem (b : Bool) (g : Fin 4) : liftPair b g ∈ fullKernel := by
  change (doubledOn interior).mulVec (liftPair b g) = 0
  apply (doubled_iff _ _).mpr
  rw [lift_eval]
  have mem := (mem_tangent _).mpr (vector_tangent g)
  exact ((mem_tangent _).mp (tangent.smul_mem _ mem)).1

private theorem lift_selected (b c : Bool) (g j : Fin 4) :
    liftPair b g (c,site j) = if (c,j) = (b,g) then 4 else 0 := by
  cases b <;> cases c <;> simp [liftPair, site, data_selected]

private theorem read_onto : Function.Surjective readPair := by
  intro v
  let y := ∑ p : Bool × Fin 4, (v p / 4) • liftPair p.1 p.2
  have hy : y ∈ fullKernel := by
    apply fullKernel.sum_mem
    intro g _
    exact fullKernel.smul_mem _ (lift_mem g.1 g.2)
  refine ⟨⟨y,hy⟩, ?_⟩
  funext p
  change y (p.1,site p.2) = v p
  simp [y, Finset.sum_apply, lift_selected]

theorem full_rank : (doubledOn interior).rank = 42 := by
  have d := (LinearEquiv.ofBijective readPair ⟨read_inj, read_onto⟩).finrank_eq
  rw [Module.finrank_fintype_fun_eq_card, show Fintype.card (Bool × Fin 4) = 8 by decide] at d
  have t := (doubledOn interior).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, d, Module.finrank_fintype_fun_eq_card,
    show Fintype.card (Bool × Positions interior) = 50 by decide +kernel] at t
  omega

end BHChartProjection
end
