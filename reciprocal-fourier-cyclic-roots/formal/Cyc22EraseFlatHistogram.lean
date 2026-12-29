module

import Cyc22EraseLiveLabels
public import Cyc22EraseFlatVeto
public import Cyc22EraseLiveFold

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo.Flat
open scoped BigOperators Classical
open Split.Dyad (chi chi_add)

variable {q : ℂ} {M : Finset K11} {l m : K11}

theorem flat_weight (hq : IsPrimitiveRoot q 22) (w : K11 → ℤ)
    (z : (∑ t, (w t : ℂ) * chi q t) = 0) :
    (∀ t, w t = w 0) ∧ (∑ t, w t) = 11 * w 0 := by
  have flat (t : K11) : w t = w 0 := by
    simpa [Split.Trace.fold] using Split.Trace.same_fold hq w (fun j => j) z t
  refine ⟨flat,?_⟩
  calc
    _ = ∑ _t : K11, w 0 := Finset.sum_congr rfl (fun t _ => flat t)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, show Fintype.card K11 = 11 by decide]
      simp

/-- Counts of ordered pairs giving the prescribed linear combination. -/
@[expose] def histogram (M : Finset K11) (a b t : K11) : ℤ :=
  ∑ x ∈ M, tick M (fun y => a*x+b*y) t

theorem hist_value {K : Type} [CommRing K] (M : Finset K11) (a b : K11) (f : K11 → K) :
    (∑ t, (histogram M a b t : K)*f t) = ∑ x ∈ M, ∑ y ∈ M, f (a*x+b*y) := by
  simp only [histogram, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro x _
  exact tick_value M (fun y => a*x+b*y) f

theorem hist_product (hq : IsPrimitiveRoot q 22) (M : Finset K11) (a b : K11) :
    (∑ t, (histogram M a b t : ℂ)*chi q t) = freq q M a * freq q M b := by
  rw [hist_value]
  simp only [freq, chi_add hq, ← Finset.mul_sum, ← Finset.sum_mul]

theorem hist_count (M : Finset K11) (a b : K11) :
    ∑ t, histogram M a b t = (M.card : ℤ) * M.card := by
  simpa [nsmul_eq_mul] using hist_value M a b (fun _ => (1 : ℤ))

theorem frequency_ne (hq : IsPrimitiveRoot q 22)
    (lo : 3 ≤ M.card) (hi : M.card ≤ 5) (d : K11) : freq q M d ≠ 0 := by
  intro bad
  let v := tick M (fun x => d*x)
  have z : (∑ t, (v t : ℂ)*chi q t) = 0 :=
    (tick_value M (fun x => d*x) (chi q)).trans bad
  have weight : (∑ t, v t) = (M.card : ℤ) := by
    simpa [v, nsmul_eq_mul] using tick_value M (fun x => d*x) (fun _ => (1 : ℤ))
  have e := weight.symm.trans (flat_weight hq v z).2
  have div : (11:ℤ) ∣ (M.card:ℤ) := ⟨v 0,e⟩
  rcases three_to_five lo hi with f|f|f
  · rw [f] at div
    exact (by decide : ¬ (11:ℤ) ∣ ((3:ℕ):ℤ)) div
  · rw [f] at div
    exact (by decide : ¬ (11:ℤ) ∣ ((4:ℕ):ℤ)) div
  · rw [f] at div
    exact (by decide : ¬ (11:ℤ) ∣ ((5:ℕ):ℤ)) div

theorem hist_identity (hq : IsPrimitiveRoot q 22)
    (cross : freq q M (-l) * freq q M (1-m) = freq q M (-m) * freq q M (1-l)) :
    ∀ t : K11, histogram M (-l) (1-m) t = histogram M (-m) (1-l) t := by
  let w := fun t => histogram M (-l) (1-m) t - histogram M (-m) (1-l) t
  have z : (∑ t, (w t : ℂ)*chi q t) = 0 := by
    simp only [w, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, hist_product hq, cross, sub_self]
  have mass : (∑ t, w t) = 0 := by
    simp only [w, Finset.sum_sub_distrib, hist_count, sub_self]
  obtain ⟨flat, total⟩ := flat_weight hq w z
  have killed : w 0 = 0 := (mul_eq_zero.mp (total.symm.trans mass)).resolve_left (by decide)
  intro t
  exact sub_eq_zero.mp ((flat t).trans killed)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo.Flat
end
