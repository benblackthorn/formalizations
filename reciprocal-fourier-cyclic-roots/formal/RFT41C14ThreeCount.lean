module

public import RFT41C14PureCount

public section

/- Independent width-3 mixed rule, with exact pure count and the two physical bit roles. Larger
widths stay as actual rank sums. -/
noncomputable section
namespace RF.T41.Fourteen.Rows
open RF.T41.Fourteen.Newton
open scoped Classical

private theorem mixed_large {U : Side} (h : ¬OneResidue 2 U) (c : 3 ≤ U.card) :
    2 ≤ large U ∧ 1 ≤ small U := by
  have a := mixed_width h false
  have b := mixed_width h true
  have d := width_sum U false
  change width U false + width U true = U.card at d
  unfold large small
  omega

theorem mixed_three {q : ℂ} (hq : IsPrimitiveRoot q 14) (t : ℕ)
    (ht : 3 ≤ t) : mixed q 3 t = 0 := by
  unfold mixed
  refine Finset.sum_eq_zero ?_
  rintro ⟨U,V⟩ _
  change (if U.card = 3 ∧ V.card = t ∧ ¬OneResidue 2 U ∧ ¬OneResidue 2 V
    then (defect (actual q) (U,V) : ℤ) else 0) = 0
  split_ifs with h
  · obtain ⟨hu,hv,a,b⟩ := h
    obtain ⟨j,k⟩ := mixed_large a (le_of_eq hu.symm)
    obtain ⟨l,m⟩ := mixed_large b (by omega)
    have r := sorted_rank hq U V
    change min (large U) (large V) + min (small U) (small V) ≤ actual q (U,V) at r
    have z : min U.card V.card - actual q (U,V) = 0 := by omega
    change ((min U.card V.card - actual q (U,V) : ℕ) : ℤ) = 0
    rw [z,Nat.cast_zero]
  · rfl

theorem ordered_three {q : ℂ} (hq : IsPrimitiveRoot q 14) (t : ℕ) (ht : 3 ≤ t) :
    mass q 3 t = 70 * (21 * ((4:ℕ).choose t : ℤ)) +
      84 * (2 * ((7:ℕ).choose t : ℤ)) := by
  rw [separate hq (by decide : 0 < 3) ht,
    pure_formula (by decide : 3 ≤ 3) (by decide : 3 ≤ 7) ht,
    pure_formula (by decide : 3 ≤ 3) (by decide : 3 ≤ 7) (le_refl 3),
    mixed_three hq t ht]
  norm_num [aggregate,Htotal,Nat.choose]

theorem strip_three {q : ℂ} (hq : IsPrimitiveRoot q 14) :
    strip q 3 = 4200 := by
  calc
    _ = ∑ d ∈ Finset.range 9, weight 3 (3+d) *
       (70 * (21 * ((4:ℕ).choose (3+d) : ℤ)) +
         84 * (2 * ((7:ℕ).choose (3+d) : ℤ))) := by
      unfold strip
      refine Finset.sum_congr rfl ?_
      intro d _
      rw [ordered_three hq (3+d) (by omega)]
    _ = _ := by norm_num [Finset.sum_range_succ,weight,Nat.choose]

theorem through_three {q : ℂ} (hq : IsPrimitiveRoot q 14) :
    labelled q = -10396064 + strip q 4 + strip q 5 + strip q 6 + strip q 7 := by
  rw [through_two hq,strip_three hq]
  ring

end RF.T41.Fourteen.Rows
