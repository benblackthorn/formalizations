module

public import Cyc22ErasePinNormalize

public section

/- The marked Radial predicate is decided by the remaining scalar
   on any ONE prescribed pair of lines and any valid coefficient pin.
   This is not a claim of universal scalar nonvanishing. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.RadialBlock.Pin
open scoped BigOperators Classical

variable {q : ℂ} {A V : Finset G} {h w h' w' z z' : G → ℂ}

/-- Signed radial ratio sum for the completed column vector. -/
@[expose] def value (q : ℂ) (A V : Finset G) (w z : G → ℂ) :=
  -(∑ i ∈ Aᶜ, wave q z i / wave q w i) + ∑ j ∈ V, z j / w j

theorem light (T : Finset G) (u u' x x' : G → ℂ) (c d t : ℂ)
    (nz : ExactSupport x T) (nz' : ExactSupport x' T)
    (out : ∀ j, x' j = d * x j)
    (add : ∀ j, c * u' j = u j + t * x j) :
    c*d*(∑ j ∈ T, u' j / x' j) = (∑ j ∈ T, u j / x j) + (T.card : ℂ)*t := by
  have card : (T.card : ℂ)*t = ∑ _j ∈ T, t := by rw [Finset.sum_const,nsmul_eq_mul]
  rw [Finset.mul_sum,card,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  apply mul_right_cancel₀ ((nz' j).mpr hj)
  calc
    _ = c*d*u' j := by rw [mul_assoc,div_mul_cancel₀ _ ((nz' j).mpr hj)]
    _ = d * (u j + t*x j) := by rw [← add j]; ring
    _ = d * ((u j / x j + t)*x j) := by
      rw [add_mul,div_mul_cancel₀ _ ((nz j).mpr hj)]
    _ = _ := by rw [out j]; ring

theorem compare (ca : A.card = 11) (cv : V.card = 11)
    (line : Lines q A V h w) (other : Lines q A V h' w') (c d t : ℂ)
    (out : ∀ j, w' j = d * w j)
    (add : ∀ j, c * z' j = z j + t * w j) :
    c*d*value q A V w' z' = value q A V w z := by
  have order : Fintype.card G = 22 := ZMod.card 22
  have cc : (Aᶜ).card = V.card := by rw [Finset.card_compl,order,ca,cv]
  have diff : c • z' - z = t • w := by
    funext j
    change c * z' j - z j = t * w j
    rw [add j,add_comm,add_sub_cancel_right]
  have freq (i : G) : c * wave q z' i = wave q z i + t * wave q w i := by
    have e := wave_diff q z z' c i
    have lin : fwd q (t • w) i = t * wave q w i := by
      rw [← wave_read]
      exact map_smul (readWave q i) t w
    rw [diff,lin] at e
    exact (sub_eq_iff_eq_add.mp e.symm).trans (add_comm _ _)
  have first := light Aᶜ (wave q z) (wave q z') (wave q w) (wave q w') c d t
    line.2.2.2 other.2.2.2 (wave_scale q out) freq
  have last := light V z z' w w' c d t line.2.1 other.2.1 out add
  unfold value
  rw [mul_add,mul_neg,first,last,cc]
  ring

theorem radial_at (hq : IsPrimitiveRoot q 22) (k : ↥(roster q))
    (line : Lines q k.val.1 k.val.2 h w)
    (I : ↥(k.val.1)) (L : ↥(k.val.2))
    (p : ↥(k.val.2) → ℂ) (pin : Pinned q k.val.1 k.val.2 h L p) :
    Radial q k.val.1 k.val.2 ↔
      value q k.val.1 k.val.2 w (RadialBlock.fill q k.val.2 h p) ≠ 0 := by
  obtain ⟨ca,_,cv,rk⟩ := actual_masks q k
  rw [reduce_radial hq k]
  constructor
  · rintro ⟨h₁,w₁,p₁,other,rows,nz⟩
    obtain ⟨c,hc,sc⟩ := left_scale ca cv rk line other I L
    obtain ⟨d,hd,sd⟩ := right_scale cv rk line other L
    obtain ⟨t,eqn⟩ := shift cv rk line other L sc p p₁ pin.2 rows
    rw [← compare ca cv line other c d t sd eqn]
    exact mul_ne_zero (mul_ne_zero hc hd) nz
  · intro nz
    exact ⟨h,w,p,line,pin.2,nz⟩

theorem original (hq : IsPrimitiveRoot q 22) (k : ↥(roster q))
    (line : Lines q k.val.1 k.val.2 h w)
    (I : ↥(k.val.1)) (L : ↥(k.val.2)) :
    ∃! p : ↥(k.val.2) → ℂ, Pinned q k.val.1 k.val.2 h L p ∧
      (Radial q k.val.1 k.val.2 ↔
        value q k.val.1 k.val.2 w (RadialBlock.fill q k.val.2 h p) ≠ 0) := by
  obtain ⟨ca,_,cv,rk⟩ := actual_masks q k
  obtain ⟨p,pin,u⟩ := solve ca cv rk line I L
  exact ⟨p,⟨pin,radial_at hq k line I L p pin⟩,fun v hv => u v hv.1⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.RadialBlock.Pin
end
