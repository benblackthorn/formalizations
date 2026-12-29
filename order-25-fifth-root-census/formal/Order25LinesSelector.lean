module

public import Order25LinesEntries
import Order25LinesMoments
import Mathlib.Data.Fintype.EquivFin

/-! Use a column selector to recover the five-by-five column grid. -/

public section

namespace LegendrePairs.Order25.Lines

theorem selector (w : Axis → F) (U : Axis → ℂ) (k : F) :
    (∑ d : F, (∑ j : Axis, tone (d*w j) * U j) * tone (-(d*k))) =
      5 * ∑ j : Axis, if w j = k then U j else 0 := by
  have hj (j : Axis) :
      (∑ d : F, tone (d*w j) * U j * tone (-(d*k))) =
        5 * (if w j = k then U j else 0) := by
    calc
      _ = (∑ d : F, tone ((w j - k)*d)) * U j := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [show (w j-k)*d = d*w j+ -(d*k) by ring,tone_add]
        ring
      _ = _ := by
        by_cases h : w j=k
        · simp [h,tone_zero,F,ZMod.card]
        · rw [orth _ (sub_ne_zero.mpr h),ite_eq_right h,zero_mul,mul_zero]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => hj j

variable {X : Expo} {R : Equiv.Perm Axis} {w : Axis → F}

/-- No nonempty-fibre hypothesis: the selector computes the cardinal
    of each actual level set on the original labelled column domain. -/
theorem five_columns (hx : Bands X)
    (hr : ∀ s z j, X (R (s,z)) j = X (R (s,0)) j + z*w j) (k : F) :
    Fintype.card {j : Axis // w j = k} = 5 := by
  have hs (d : F) : (∑ j : Axis, tone (d*w j) * (1 : ℂ)) =
      if d=0 then (25 : ℂ) else 0 := by
    by_cases hd : d=0
    · simp [hd,tone_zero]
    rw [ite_eq_right hd]
    have hn : R (0,d) ≠ R (0,0) := fun e => hd (congrArg Prod.snd (R.injective e))
    calc
      _ = ∑ j, tone (X (R (0,d)) j - X (R (0,0)) j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hr 0 d j,mul_one,add_sub_cancel_left]
      _ = 0 := hx _ _ hn
  have ht : (∑ j : Axis, if w j=k then (1 : ℂ) else 0) =
      (Fintype.card {j : Axis // w j=k} : ℂ) := by
    rw [Fintype.card_subtype,← Finset.sum_filter]
    simp
  have hw := selector w (fun _ => 1) k
  rw [ht] at hw
  simp only [hs,ite_mul,zero_mul] at hw
  have h25 : (25 : ℂ) = 5 * (Fintype.card {j : Axis // w j=k} : ℂ) := by
    simpa [tone_zero] using hw
  have h5 : (Fintype.card {j : Axis // w j=k} : ℂ) = 5 := by
    apply mul_left_cancel₀ (by norm_num : (5 : ℂ) ≠ 0)
    rw [← h25]
    norm_num
  exact_mod_cast h5

theorem column_grid (hx : Bands X)
    (hr : ∀ s z j, X (R (s,z)) j = X (R (s,0)) j + z*w j) :
    ∃ S : Equiv.Perm Axis, ∀ k y : F, w (S (k,y)) = k := by
  classical
  let r : ∀ k : F, F ≃ {j : Axis // w j=k} :=
    fun k => Fintype.equivOfCardEq ((ZMod.card 5).trans (five_columns hx hr k).symm)
  let m := fun i : Axis => (r i.1 i.2).val
  have hm (i : Axis) : w (m i) = i.1 := (r i.1 i.2).property
  have hi : Function.Injective m := by
    rintro ⟨k,y⟩ ⟨l,z⟩ he
    have hk : k=l := (hm (k,y)).symm.trans ((congrArg w he).trans (hm (l,z)))
    subst l
    have hy : y=z := (r k).injective (Subtype.ext he)
    rw [hy]
  exact ⟨Equiv.ofBijective m ⟨hi,(self_iff m).mp hi⟩,fun k y => hm (k,y)⟩

end LegendrePairs.Order25.Lines
