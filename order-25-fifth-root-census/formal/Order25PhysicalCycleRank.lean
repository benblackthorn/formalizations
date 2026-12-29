module

public import Order25ScalarCycleSums
public import Order25PhysicalFixedFibreReadback
public import Mathlib.Logic.Equiv.Prod
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-! Obtain the fixed dimension and number of fixed phases from cycle sums on the quotient. -/

public section

-- Use the commutative ring structure on the phase field in all the linear maps.
attribute [local instance high] CommRing.toRing

noncomputable section
namespace Order25.RowIncidence.Geometry.CountAct.Physical

open Module Offsets
open Order25.ScalarCycleSums
open LegendrePairs.Order25.Lines.Orbit (Gamma Stable clock mass)
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- The original physical slots (key k, input s), not anchored coordinates. -/
@[expose] def physicalSlotPermutation (g : Gamma) : Equiv.Perm Slot :=
  Equiv.prodCongr (_root_.Order25.RowIncidence.Geometry.act g.2 (Equiv.refl F)) g.1

theorem physicalSlotPermutation_read (g : Gamma) (i : Slot) :
    physicalSlotPermutation g i = (clock g i.1,g.1 i.2) :=
  rfl

/-- Orbits of the induced permutation of the physical slots (k,s). -/
abbrev PhysicalCycles (g : Gamma) := Cycle (physicalSlotPermutation g)

/-- Assign to each cycle the sum of the entries of the board along that cycle. -/
abbrev physicalCycleSum (g : Gamma) : Board →ₗ[F] (PhysicalCycles g → F) :=
  scalarCycleSum (physicalSlotPermutation g)

/-- Sum the original four-strip space on the original slot cycles. -/
def cycleStripImage (g : Gamma) (L : Labels) : Submodule F (PhysicalCycles g → F) :=
  (LinearMap.ker (phase L)).map (physicalCycleSum g)

theorem cycleStripImage_read (g : Gamma) (L : Labels) (z : PhysicalCycles g → F) :
    z ∈ cycleStripImage g L ↔ ∃ f b j h : F → F,
      physicalCycleSum g (fun i =>
        f i.2 + b i.1 + i.1*j i.2 + read L i.1 i.2*h i.1) = z := by
  unfold cycleStripImage
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨X,hX,e⟩
    obtain ⟨f,b,j,h,hr⟩ := (phase_kernel L X).mp hX
    have hz : X = fun i : Slot => f i.2 + b i.1 + i.1*j i.2 + read L i.1 i.2*h i.1 :=
      funext fun i => hr i.1 i.2
    exact ⟨f,b,j,h,(congrArg (physicalCycleSum g) hz).symm.trans e⟩
  · rintro ⟨f,b,j,h,e⟩
    let Y : Board := fun i => f i.2 + b i.1 + i.1*j i.2 + read L i.1 i.2*h i.1
    have hY : Y ∈ LinearMap.ker (phase L) :=
      (phase_kernel L Y).mpr ⟨f,b,j,h,fun _ _ => rfl⟩
    exact ⟨Y,hY,e⟩

private theorem pullDifference_eq_rawMove (g : Gamma) :
    pullDifference (physicalSlotPermutation g) = rawMove g - LinearMap.id := by
  apply LinearMap.ext
  intro X
  funext i
  change pullDifference (physicalSlotPermutation g) X i = X (clock g i.1,g.1 i.2) - X i
  rw [pullDifference_apply,physicalSlotPermutation_read]

private theorem ker_physicalCycleSum (g : Gamma) :
    LinearMap.ker (physicalCycleSum g) = LinearMap.range (rawMove g - LinearMap.id) := by
  rw [ker_scalarCycleSum_eq_range,pullDifference_eq_rawMove]

/-- The cycle-sum quotient and the actual descended movement cokernel
have the same finite dimension, since the two maps from the same raw
board are onto and have exactly the same kernel. -/
private theorem cycle_quotient_finrank (g : Gamma) (L : Labels) (hg : Stable g L) :
    finrank F (Space L ⧸ LinearMap.range (fixedDescend g L hg - LinearMap.id)) =
      finrank F ((PhysicalCycles g → F) ⧸ cycleStripImage g L) := by
  let R := LinearMap.range (fixedDescend g L hg - LinearMap.id)
  let S := cycleStripImage g L
  let p := R.mkQ.comp (phase L)
  let q := S.mkQ.comp (physicalCycleSum g)
  let K₀ := LinearMap.ker (phase L) ⊔ LinearMap.range (rawMove g - LinearMap.id)
  have hp : Function.Surjective p := R.mkQ_surjective.comp (phase_onto L)
  have hq : Function.Surjective q :=
    S.mkQ_surjective.comp (scalarCycleSum_onto (physicalSlotPermutation g))
  have kp : LinearMap.ker p = K₀ := by
    change LinearMap.ker (R.mkQ.comp (phase L)) = _
    rw [LinearMap.ker_comp,Submodule.ker_mkQ]
    exact raw_preimage g L hg
  have kq : LinearMap.ker q = K₀ := by
    change LinearMap.ker ((cycleStripImage g L).mkQ.comp (physicalCycleSum g)) = _
    rw [LinearMap.ker_comp,Submodule.ker_mkQ,cycleStripImage,
      Submodule.comap_map_eq,ker_physicalCycleSum]
  have ep := p.finrank_range_add_finrank_ker
  have eq := q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hp,finrank_top,kp] at ep
  rw [LinearMap.range_eq_top.mpr hq,finrank_top,kq] at eq
  exact Nat.add_right_cancel (ep.trans eq.symm)

/-- The two printed formulas for b(P), on the same actual stable actor
and the original 25 by 45 matrix. Singleton cycles are included. -/
theorem physical_fixed_cycle_rank (g : Gamma) (L : Labels) (hg : Stable g L) :
    25 - (matrixAt (read L) g.1 g.2.1.val g.2.2).rank =
      Nat.card (PhysicalCycles g) - finrank F (cycleStripImage g L) := by
  classical
  let : Fintype (PhysicalCycles g) :=
    Fintype.ofSurjective (cycleLabel (physicalSlotPermutation g))
      (fun c => Quotient.inductionOn c (fun i => ⟨i,rfl⟩))
  have hfin : finrank F (PhysicalCycles g → F) = Nat.card (PhysicalCycles g) := by
    rw [finrank_fintype_fun_eq_card,Nat.card_eq_fintype_card]
  calc
    _ = finrank F (Space L ⧸ LinearMap.range (fixedDescend g L hg - LinearMap.id)) :=
      (physical_fixed_cokernel_dimensions g L hg).2.symm
    _ = finrank F ((PhysicalCycles g → F) ⧸ cycleStripImage g L) :=
      cycle_quotient_finrank g L hg
    _ = _ := by rw [Submodule.finrank_quotient,hfin]

/-- The cycle-sum exponent is the dimension of the fixed space. Five to that power counts the
fixed pages, without division by the cycle lengths in F₅. -/
theorem physical_cycle_fixed_mass (g : Gamma) (L : Labels) (hg : Stable g L) :
    Nat.card ↥(LinearMap.ker (fixedDescend g L hg - LinearMap.id)) =
      5 ^ (Nat.card (PhysicalCycles g) - finrank F (cycleStripImage g L)) ∧
    mass g L = 5 ^ (Nat.card (PhysicalCycles g) - finrank F (cycleStripImage g L)) ∧
    0 < mass g L := by
  have hr := physical_fixed_cycle_rank g L hg
  have hm := (mass_matrixAt g L hg).trans (congrArg (fun n : ℕ => 5^n) hr)
  refine ⟨(physical_fixed_kernel_card g L hg).trans (congrArg (fun n : ℕ => 5^n) hr),
    hm,?_⟩
  rw [hm]
  exact Nat.pow_pos (by decide)

end Order25.RowIncidence.Geometry.CountAct.Physical
end
