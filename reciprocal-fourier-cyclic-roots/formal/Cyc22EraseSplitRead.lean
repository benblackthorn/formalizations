module

public import Cyc22EraseSplitDyad

public section

/- The moving origin is the common missing frequency h. The
   equality below tests the actual long coordinate at its own key l. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Dyad
open scoped BigOperators Classical

variable {q : ℂ} {A V : Finset G} {x : G → ℂ}

/-- Doubled modulated layer value with a correcting character phase. -/
@[expose] def gain (q : ℂ) (x : G → ℂ) (b : Bool) (s h l : F) :=
  2 * chi q (-(l*h)) * amp q x b h s

theorem paired_row (hq : IsPrimitiveRoot q 22) (hx : x ∈ K q A V)
    (empty : (paired Aᶜ).card = 0)
    (b : Bool) (s t : F) (ne : s ≠ t) (pair : layer V b = {s,t})
    (h : F) (vh : h ∈ vacant A) (l : F) (d : Bool) (j : F) (hj : j ∈ layer Aᶜ d) :
    phase q (-(tag (!b) l)) (tag d j) * fwd q x (tag d j) =
      (if d then -1 else 1) * gain q x b s h l *
        (atom q h (s-l) j - atom q h (t-l) j) := by
  rw [input_pair hq hx empty b s t ne pair d j hj]
  calc
    _ = 2 * ((phase q (-(tag (!b) l)) (tag d j) * phase q (tag d j) (tag b s)) *
          x (tag b s) +
        (phase q (-(tag (!b) l)) (tag d j) * phase q (tag d j) (tag b t)) *
          x (tag b t)) := by ring
    _ = 2 * ((if d then -1 else 1) * chi q (-(l*h)) *
          (atom q h (s-l) j * amp q x b h s + atom q h (t-l) j * amp q x b h t)) := by
      rw [shift hq b d h s l j,shift hq b d h t l j]
      unfold amp
      ring
    _ = _ := by
      rw [vacancy hq hx b s t ne pair h vh]
      unfold gain
      ring

theorem paired_sum (hq : IsPrimitiveRoot q 22) (hx : x ∈ K q A V)
    (empty : (paired Aᶜ).card = 0)
    (b : Bool) (s t : F) (ne : s ≠ t) (pair : layer V b = {s,t})
    (h : F) (vh : h ∈ vacant A) (l : F) (d : Bool) :
    (∑ j : Key, phase q (-(tag (!b) l)) (tag d j) * fwd q x (tag d j)) =
      (if d then -1 else 1) * gain q x b s h l *
        ((∑ j ∈ layer Aᶜ d, atom q h (s-l) j) - ∑ j ∈ layer Aᶜ d, atom q h (t-l) j) := by
  let row (j : Key) := phase q (-(tag (!b) l)) (tag d j) * fwd q x (tag d j)
  have trunc : (∑ j ∈ layer Aᶜ d, row j) = ∑ j : Key, row j := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have mem : tag d j ∈ A := by
      by_contra out
      exact hj ((in_layer Aᶜ d j).mpr (Finset.mem_compl.mpr out))
    unfold row
    rw [hx.2 _ mem,mul_zero]
  change (∑ j : Key, row j) = _
  erw [← trunc,← Finset.sum_sub_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j hj => paired_row hq hx empty b s t ne pair h vh l d j hj)

theorem missing_iff (hq : IsPrimitiveRoot q 22)
    (one : ExactSupport x V) (two : ExactSupport (wave q x) Aᶜ)
    (empty : (paired Aᶜ).card = 0)
    (b : Bool) (s t : F) (ne : s ≠ t) (pair : layer V b = {s,t})
    (h : F) (vh : h ∈ vacant A) (l : F) :
    l ∉ layer V (!b) ↔ spectrum q Aᶜ h (s-l) = spectrum q Aᶜ h (t-l) := by
  have hx := present (A := A) one two
  have eqn :
      fwd q (fwd q x) (-(tag (!b) l)) =
      gain q x b s h l * (spectrum q Aᶜ h (s-l) - spectrum q Aᶜ h (t-l)) := by
    change (∑ k, phase q (-(tag (!b) l)) k * fwd q x k) = _
    rw [two_sums,paired_sum hq hx empty b s t ne pair h vh l false,
      paired_sum hq hx empty b s t ne pair h vh l true,read_sheet,read_sheet]
    simp; ring
  have gs : (show Key from s) ∈ layer V b := by
    rw [pair]
    exact Finset.mem_insert_self _ _
  have nz := (one _).mpr ((in_layer V b s).mp gs)
  have unit : gain q x b s h l ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (chi_ne hq _)) (mul_ne_zero (chi_ne hq _) nz)
  have inv := twice hq x (-(tag (!b) l))
  rw [neg_neg,eqn,mul_eq_zero,or_iff_right unit,sub_eq_zero] at inv
  erw [in_layer,← one,not_not]
  exact inv.symm

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Dyad
end
