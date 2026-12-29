module

public import Cyc22EraseDerivTerms

public section

/- Both sides include all original labels. At a heavy slot the
   multiplier is zero by its reference value, not a quotient 0/0. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer
open scoped BigOperators Classical

variable {q : ℂ} {k : ↥(roster q)} {h w a : G → ℂ}

variable (c : Choice q k h w) (m : Marks q k h w)

include m

theorem lp_heavy (i : G) (hi : i ∈ A q k) : lp q k w i = 0 := by
  rw [lp,(m.time i).mpr hi,scalar,map_zero,zero_mul]

theorem rp_heavy (j : G) (hj : j ∈ B q k) : rp q k w j = 0 := by
  rw [rp,(m.freq j).mpr hj,scalar,map_zero,zero_mul]

theorem lp_mul (i : G) : lp q k w i * Xv i = scalar (wave q w i) * den q k := by
  by_cases hi : i ∈ A q k
  · rw [lp_heavy m i hi,(m.time i).mpr hi,scalar,map_zero,zero_mul,zero_mul]
  have light := Finset.mem_compl.mpr hi
  rw [lp,den,← Finset.mul_prod_erase ((A q k)ᶜ) Xv light]
  ring

theorem rp_mul (j : G) : rp q k w j * Yv q j = scalar (wave q (wave q w) j) * den q k := by
  by_cases hj : j ∈ B q k
  · rw [rp_heavy m j hj,(m.freq j).mpr hj,scalar,map_zero,zero_mul,zero_mul]
  have light := Finset.mem_compl.mpr hj
  rw [rp,den,← Finset.mul_prod_erase ((B q k)ᶜ) (Yv q) light]
  ring

theorem pt_lp (i : G) (hi : i ∈ (A q k)ᶜ) : pt q h w (lp q k w i) = pt q h w (den q k) := by
  have e := congrArg (pt q h w) (lp_mul m i)
  rw [map_mul,map_mul,pt_x,pt_c,mul_comm (wave q w i)] at e
  exact mul_right_cancel₀ (fun z => Finset.mem_compl.mp hi ((m.time i).mp z)) e

theorem pt_rp (j : G) (hj : j ∈ (B q k)ᶜ) : pt q h w (rp q k w j) = pt q h w (den q k) := by
  have e := congrArg (pt q h w) (rp_mul m j)
  rw [map_mul,map_mul,pt_y,pt_c,mul_comm (wave q (wave q w) j)] at e
  exact mul_right_cancel₀ (fun z => Finset.mem_compl.mp hj ((m.freq j).mp z)) e

theorem pt_den : pt q h w (den q k) ≠ 0 := by
  rw [den,map_mul,map_prod,map_prod]
  apply mul_ne_zero
  · apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    rw [pt_x]
    exact fun z => Finset.mem_compl.mp hi ((m.time i).mp z)
  · apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    rw [pt_y]
    exact fun z => Finset.mem_compl.mp hj ((m.freq j).mp z)

theorem pt_weight : pt q h w (lp q k w c.L) ≠ 0 := by
  rw [pt_lp m c.L (gauge_sep c m).2]
  exact pt_den m

theorem pt_clear : pt q h w (clearedRow c) = 0 := by
  have hx : (∑ i ∈ A q k, pt q h w (lp q k w i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [lp_heavy m i hi,map_zero]
  have hy : (∑ j ∈ B q k, pt q h w (rp q k w j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [rp_heavy m j hj,map_zero]
  have sx : (∑ i, pt q h w (lp q k w i)) = (((A q k)ᶜ).card : ℂ) * pt q h w (den q k) := by
    rw [split_sum (A q k),hx,zero_add]
    rw [Finset.sum_congr rfl (fun i hi => pt_lp m i hi),
      Finset.sum_const,nsmul_eq_mul]
  have sy : (∑ j, pt q h w (rp q k w j)) = (((B q k)ᶜ).card : ℂ) * pt q h w (den q k) := by
    rw [split_sum (B q k),hy,zero_add]
    rw [Finset.sum_congr rfl (fun j hj => pt_rp m j hj),
      Finset.sum_const,nsmul_eq_mul]
  obtain ⟨ca,cb,_⟩ := actual_masks q k
  have n : ((A q k)ᶜ).card = ((B q k)ᶜ).card := by
    rw [Finset.card_compl,Finset.card_compl,ca,cb]
  simp only [clearedRow,map_add,map_sum,map_mul,α,β,map_neg,map_one,
    pt_s,zero_mul,add_zero,mul_one,mul_neg,Finset.sum_neg_distrib,sx,sy,n,add_neg_cancel]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer
end
