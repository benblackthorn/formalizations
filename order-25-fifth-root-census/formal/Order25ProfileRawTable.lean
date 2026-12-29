module

public import Order25ProfileRawFibre
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Compute the fixed count from the span of the corresponding table. -/

public section

-- Use the commutative ring structure on the phase field in all the linear maps.
attribute [local instance high] CommRing.toRing

noncomputable section
namespace Order25.RowIncidence.Geometry.CountAct.Physical

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open Module Offsets
open LegendrePairs.Order25.Lines.Orbit (Gamma Stable clock mass)

/-- The four independent coefficient words f,b,j,h and the physical movement board.
Independence here refers to parameter slots, not to the images of the columns. -/
abbrev Tape := F ⊕ (F ⊕ (F ⊕ (F ⊕ Slot)))

private def splice (f b j h : F → F) (Y : Board) : Tape → F :=
  Sum.elim f (Sum.elim b (Sum.elim j (Sum.elim h Y)))

private theorem split_tape (z : Tape → F) :
    ∃ f b j h : F → F, ∃ Y : Board, splice f b j h Y = z := by
  refine ⟨fun s => z (.inl s), fun k => z (.inr (.inl k)),
    fun s => z (.inr (.inr (.inl s))), fun k => z (.inr (.inr (.inr (.inl k)))),
    fun t => z (.inr (.inr (.inr (.inr t)))), ?_⟩
  funext c
  rcases c with _|_|_|_|_ <;> rfl

/-- Movement is a pullback: column t contributes +1 at a row whose image is t,
and −1 at the row t itself. A fixed slot contributes zero. -/
@[expose] def table (g : Gamma) (L : Labels) : Matrix Slot Tape F :=
  Matrix.of fun i =>
    Sum.elim (fun a => if a = i.2 then (1:F) else 0)
      (Sum.elim (fun a => if a = i.1 then (1:F) else 0)
        (Sum.elim (fun a => if a = i.2 then i.1 else 0)
          (Sum.elim (fun a => if a = i.1 then (L i.1).val i.2 else 0)
            (fun t => (if t = (clock g i.1,g.1 i.2) then (1:F) else 0) -
              (if t = i then (1:F) else 0)))))

private theorem single_site_sum {ι : Type} [Fintype ι] [DecidableEq ι]
    (i : ι) (a : F) (f : ι → F) :
    (∑ t, (if t=i then a else 0) * f t) = a*f i := by
  calc
    _ = ∑ t, if t=i then a*f t else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases e : t=i
      · simp only [ite_eq_left e]
      · simp only [ite_eq_right e,zero_mul]
    _ = _ := Fintype.sum_ite_eq' i (fun t => a*f t)

private theorem table_read (g : Gamma) (L : Labels) (f b j h : F → F)
    (Y : Board) (k s : F) :
    (table g L).mulVecLin (splice f b j h Y) (k,s) =
      f s + b k + k*j s + (L k).val s*h k + (Y (clock g k,g.1 s) - Y (k,s)) := by
  change (∑ c : Tape, table g L (k,s) c * splice f b j h Y c) = _
  simp only [Fintype.sum_sum_type]
  change (∑ a : F, (if a = s then (1:F) else 0) * f a) +
    ((∑ a : F, (if a = k then (1:F) else 0) * b a) +
    ((∑ a : F, (if a = s then k else 0) * j a) +
    ((∑ a : F, (if a = k then (L k).val s else 0) * h a) +
     ∑ t : Slot, ((if t = (clock g k,g.1 s) then (1:F) else 0) -
       (if t = (k,s) then (1:F) else 0)) * Y t))) = _
  simp only [sub_mul, Finset.sum_sub_distrib, single_site_sum, one_mul]
  ring

/-- No supplied rank or dimension: the exact image is the lifted quotient range. -/
theorem table_range (g : Gamma) (L : Labels) (hg : Stable g L) :
    LinearMap.range (table g L).mulVecLin =
      (LinearMap.range (fixedDescend g L hg - LinearMap.id)).comap (phase L) := by
  apply Submodule.ext
  intro X
  rw [LinearMap.mem_range,lifted_iff g L hg X]
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨f,b,j,h,Y,rfl⟩ := split_tape z
    refine ⟨Y,(phase_kernel L _).mpr ⟨f,b,j,h,?_⟩⟩
    intro k s
    change (table g L).mulVecLin (splice f b j h Y) (k,s) -
      (Y (clock g k,g.1 s) - Y (k,s)) = _
    rw [table_read,add_sub_cancel_right]
  · rintro ⟨Y,hY⟩
    obtain ⟨f,b,j,h,e⟩ := (phase_kernel L _).mp hY
    refine ⟨splice f b j h Y,?_⟩
    funext i
    rcases i with ⟨k,s⟩
    have t : X (k,s) - (Y (clock g k,g.1 s) - Y (k,s)) =
        f s + b k + k*j s + (L k).val s*h k := e k s
    rw [table_read]
    exact (sub_eq_iff_eq_add.mp t).symm

theorem table_span (g : Gamma) (L : Labels) (hg : Stable g L) :
    Submodule.span F (Set.range (table g L).col) =
      LinearMap.ker (phase L) ⊔ LinearMap.range (rawMove g - LinearMap.id) := by
  rw [← Matrix.range_mulVecLin, table_range g L hg, raw_preimage g L hg]

/-- Fixed fibre mass in characteristic five, including actors of order divisible by five. -/
theorem mass_table (g : Gamma) (L : Labels) (hg : Stable g L) :
    mass g L = 5 ^ (25 - (table g L).rank) := by
  let R := LinearMap.range (fixedDescend g L hg - LinearMap.id)
  let p := R.mkQ.comp (phase L)
  have hs : Function.Surjective p := R.mkQ_surjective.comp (phase_onto L)
  have hk : LinearMap.ker p = LinearMap.range (table g L).mulVecLin := by
    rw [table_range g L hg]
    apply Submodule.ext
    intro X
    change R.mkQ (phase L X) = 0 ↔ phase L X ∈ R
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  have hd := p.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,hk,Matrix.finrank_range_mulVecLin,
    raw_dimensions.1] at hd
  rw [mass_cokernel g L hg]
  apply congrArg (fun n : ℕ => 5^n)
  calc
    _ = finrank F (Space L ⧸ R) + (table g L).rank - (table g L).rank :=
      (Nat.add_sub_cancel _ _).symm
    _ = _ := by rw [hd]

end Order25.RowIncidence.Geometry.CountAct.Physical
end
