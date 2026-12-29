module

public import BHT11SwapCodes
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum

public section

/- The representative table is checked in both directions, not just
   by cardinality. The component equivalence uses actual edge paths. -/
noncomputable section
namespace Butson.ShiftChart.Swap.Graph.One

theorem readback (l : Labels) : label (rep l) = l := by
  rcases l with z | w
  · rcases z with ⟨i,z⟩
    rcases z with y | q
    · change label (fixedLayer i y 0) = _
      rw [label_fixed]
      simp only [stillLabel, dite_true]
    · rcases q with ⟨q,hq⟩
      change label (fixedLayer i 0 q) = _
      rw [label_fixed]
      simp only [stillLabel, dite_eq_right hq]
  · rcases w with ⟨p,k⟩
    change label (slot p (witness k).1 (witness k).2) = _
    rw [label_slot, code_witness]

theorem connect_fixed (i y q : F) :
    Path single (fixedLayer i y q) (rep (label (fixedLayer i y q))) := by
  rw [label_fixed]
  by_cases hq : q = 0
  · subst q
    simp only [stillLabel, dite_true]
    exact Path.refl _
  · simp only [stillLabel, dite_eq_right hq]
    exact fixed_path i y q hq

theorem connect_layer (p : NZ) (s r k : F) :
    Path single (layer p s r k) (rep (label (layer p s r k))) := by
  rw [label_layer]
  refine (layer_path p s r k).trans ?_
  change Path single (slot p s r)
    (slot p (witness (code s r)).1 (witness (code s r)).2)
  rcases witness_step s r with h | h
  · rw [h]
    exact Path.refl _
  · rw [h]
    exact return_path p s r

/-- Classification of the connected components using the identity twist only. -/
def cert : Certificate single Labels where
  label := label
  rep := rep
  stable := by
    intro u hu s i t j
    change u = 1 at hu
    subst u
    rw [← step_left, step_label]
  onto := readback
  connect := by
    rintro ⟨x,i,p,q⟩
    by_cases hp : p = 0
    · subst p
      rw [← fixed_cover x i q]
      exact connect_fixed _ _ _
    · obtain ⟨s,r,k,h⟩ := cover ⟨p,hp⟩ x i q
      change layer ⟨p,hp⟩ s r k = ⟨x,i,p,q⟩ at h
      rw [← h]
      exact connect_layer _ _ _ _

theorem label_count : Fintype.card Labels = 113 := by
  simp only [Labels, Still, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    card_F, card_NZ]

end Butson.ShiftChart.Swap.Graph.One
end
