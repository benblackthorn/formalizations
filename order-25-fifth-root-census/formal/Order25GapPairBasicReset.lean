module

public import Order25GapPairBasicSaturation

public section

/- When all cycle sums vanish, the potential at the next site equals the current potential
minus the step gain in F₅. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.General.UniformCase

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open LegendrePairs.Order25.Lines (tone tone_add tone_zero)

/-- A position along the line, read from the fibre when it moves and otherwise from the row. -/
def coord (a p : Axis) : F := if p.1=0 then a.1/p.2 else a.2/p.1
/-- The indicator of indices before the least nonnegative representative of −t. -/
def tailFlag (t i : F) : F := if i.val < (-t).val then 1 else 0
/-- Sum the remaining step costs up to the next position with coordinate zero. -/
def pot (T : PhaseTable) (a p : Axis) : F :=
  ∑ i, tailFlag (coord a p) i * leg T a p i

theorem coordinate (a p : Axis) (n : p ≠ (0,0)) :
    coord (pt a p 1) p = coord a p + 1 := by
  by_cases hp : p.1=0
  · have nz : p.2 ≠ 0 := fun e => n (Prod.ext hp e)
    simp only [coord,ite_eq_left hp,pt,one_mul,add_div,div_self nz]
  · simp only [coord,ite_eq_right hp,pt,one_mul,add_div,div_self hp]

theorem reset {T : PhaseTable} (zero : ∀ a p, bill T a p=0) (a p : Axis) :
    pot T (pt a p 1) p = pot T a p - leg T a p 0 := by
  by_cases e : p=(0,0)
  · subst p
    simp [leg,toll,pt]
  let t := coord a p
  have flag : ∀ t i : F, tailFlag (t+1) (i-1) =
      tailFlag t i + (if t=0 then 1 else 0) - (if i=0 then 1 else 0) := by decide
  let f := fun i => tailFlag (coord (pt a p 1) p) i * leg T (pt a p 1) p i
  have key (i : F) : f (i-1) =
      (tailFlag t i + (if t=0 then 1 else 0) - (if i=0 then 1 else 0))*leg T a p i := by
    unfold f t
    rw [coordinate a p e,flag,origin_leg,sub_add_cancel]
  have correction : (∑ i : F, (if i=0 then (1:F) else 0)*leg T a p i) = leg T a p 0 := by simp
  have full : (∑ i, leg T a p i) = 0 := zero a p
  have swell : (∑ i, (if t=0 then (1:F) else 0)*leg T a p i) = 0 := by
    rw [← Finset.mul_sum,full,mul_zero]
  calc
    _ = ∑ i : F, f (i-1) := (Equiv.sum_comp (rotate 1).symm f).symm
    _ = _ := by
      simp only [key,sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
      rw [correction,swell,add_zero]; rfl

/-- Multiply each mode by the character of the accumulated cost to remove the step weights. -/
def straighten (T : PhaseTable) : Modes ≃ₗ[ℂ] Modes where
  toFun x a p := tone (pot T a p)*x a p
  invFun x a p := tone (-pot T a p)*x a p
  left_inv x := by
    funext a p
    dsimp only
    rw [← mul_assoc,← tone_add,neg_add_cancel,tone_zero,one_mul]
  right_inv x := by
    funext a p
    dsimp only
    rw [← mul_assoc,← tone_add,add_neg_cancel,tone_zero,one_mul]
  map_add' x y := by
    funext a p
    exact mul_add _ _ _
  map_smul' c x := by
    funext a p
    exact mul_left_comm _ c _

/-- Pull a mode back by one unweighted line step at fixed frequency. -/
@[expose]
def translate (x : Modes) : Modes := fun a p => x (pt a p 1) p

theorem conjugate {T : PhaseTable} (zero : ∀ a p, bill T a p=0) (x : Modes) :
    straighten T (step basic T x) = translate (straighten T x) := by
  funext a p
  change tone (pot T a p)*step basic T x a p =
    tone (pot T (pt a p 1) p)*x (pt a p 1) p
  rw [step_at,← mul_assoc,← tone_add,reset zero,sub_eq_add_neg]

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.General.UniformCase
end
