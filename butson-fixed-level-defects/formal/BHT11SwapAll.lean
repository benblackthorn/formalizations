/- Fresh swap graph. All four units, the original State labels and
   original edge predicate. No array, solver or component-count input. -/
module

public import BHT11SwapAllTip
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option

import BHT11SwapAllGenerator

public section

namespace Butson.ShiftChart.Swap.Graph.All
noncomputable section
attribute [local instance] fivePrime

theorem Walk.same {n : ℕ} {x y : State} (w : Walk n x y) : label x = label y := by
  induction w with
  | stay n x => rfl
  | step hu s i t j => exact stable hu s i t j
  | symm p ih => exact ih.symm
  | trans p q ih ij => exact ih.trans ij

private theorem zero_layer (s i q : F) (hq : q ≠ 0) :
    Walk 1 ⟨s,i,0,q⟩ ⟨0,i,0,q⟩ := by
  by_cases hs : s = 0
  · subst s
    exact .stay _ _
  have e : perm i 0 - perm i s ≠ 0 :=
    sub_ne_zero.mpr (fun z => hs ((perm i).injective z.symm))
  have w := Walk.step (div_ne_zero hq e) s i 0 i
  unfold left right at w
  rw [sub_self,mul_zero,div_mul_cancel₀ _ e] at w
  exact w

private theorem flat {p : F} (hp : p ≠ 0) (s i : F) :
    Walk 1 ⟨s,i,p,0⟩ ⟨s,4,p,0⟩ := by
  by_cases h : i = 4
  · subst i
    exact .stay _ _
  have w := literal_step (s := s) (t := s) (m := 0) (n := 0) hp (Ne.symm h)
    (by rw [sub_self,zero_mul]) (by rw [sub_self,zero_mul])
  simpa only [mul_zero] using w

private theorem nonzero_block (p : NZ) (s i m : F) (hm : m ≠ 0) :
    Walk 11 ⟨s,i,p.val,p.val*m⟩ (rep (label ⟨s,i,p.val,p.val*m⟩)) := by
  by_cases hi : i = 4
  · subst i
    exact (Walk.stay 2 _).trans (apex_walk p s hm)
  let a := s + m*(4-i)
  have e : (⟨s,i,p.val,p.val*m⟩ : State) = regular p.val a m i := by
    unfold regular a
    rw [add_sub_cancel_right]
  rw [e]
  obtain ⟨g,_,r,_,_⟩ := generator a
  obtain ⟨d,hd,w,_⟩ := r
  have path := enter p.property hm hi w
  rw [path.same]
  exact path.trans (apex_walk p a (mul_ne_zero hm hd))

theorem connect11 (x : State) : Walk 11 x (rep (label x)) := by
  rcases x with ⟨s,i,p,q⟩
  by_cases hp : p = 0
  · subst p
    by_cases hq : q = 0
    · subst q
      simp only [label,dite_true,rep]
      exact .stay _ _
    · simp only [label,dite_true,dite_eq_right hq,rep]
      exact (zero_layer s i q hq).trans (.stay 10 _)
  by_cases hq : q = 0
  · subst q
    simp only [label,dite_eq_right hp,ite_true,rep]
    exact (flat hp s i).trans (.stay 10 _)
  have w := nonzero_block ⟨p,hp⟩ s i (q/p) (div_ne_zero hq hp)
  have e : p * (q/p) = q := (mul_comm _ _).trans (div_mul_cancel₀ _ hp)
  simpa only [e] using w

/-- Classification of the connected components when all four nonzero twists are allowed. -/
def certificate : Certificate allUnits Label where
  label := label
  rep := rep
  stable := stable
  onto := onto
  connect := fun x => (connect11 x).path

theorem card_label : Fintype.card Label = 89 := by
  simp only [Label,Fintype.card_sum,Fintype.card_prod,Fintype.card_option,card_F,card_NZ]

end
end Butson.ShiftChart.Swap.Graph.All
