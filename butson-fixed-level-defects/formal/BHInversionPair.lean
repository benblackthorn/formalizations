module

public import BHInversionBorderStatement
import BHInversionLabels
import BHT10PrimeGram

public section

noncomputable section

namespace BHInversionBorder

open BHT10Inversion (tone)
open BHT10.Fourier (mark mark_add mark_zero mark_conj mark_power ortho)
open scoped ComplexConjugate

variable {p : ℕ} [Fact p.Prime]

/-- Delete the term at zero from the nontrivial Fourier character sum. -/
private theorem punctured (z : ZMod p) (hz : z ≠ 0) :
    (∑ x : (ZMod p)ˣ, tone (z * (x : ZMod p))) = -1 := by
  have h := (ortho z).trans (ite_eq_right hz)
  rw [Fintype.sum_eq_add_sum_subtype_ne _ 0, zero_mul, mark_zero,
    ← Equiv.sum_comp (unitsEquivNeZero (G₀ := ZMod p))] at h
  change (∑ x : (ZMod p)ˣ, mark (z * (x : ZMod p))) = -1
  change 1 + (∑ x : (ZMod p)ˣ, mark ((x : ZMod p) * z)) = 0 at h
  simpa only [mul_comm z] using eq_neg_of_add_eq_zero_right h

variable [NeZero (p - 1)] {g : (ZMod p)ˣ}

private theorem total (h : orderOf g = p - 1) : (∑ j, sequence g j) = -1 := by
  have he := punctured (1 : ZMod p) one_ne_zero
  rw [← Equiv.sum_comp (powers h)] at he
  simpa only [sequence, powers_val, one_mul] using he

private theorem shift (h : orderOf g = p - 1) (s : Cycle p) :
    correlation (sequence g) s = ∑ x : (ZMod p)ˣ, tone ((1 - label g s) * (x : ZMod p)) := by
  rw [correlation, ← Equiv.sum_comp (powers h)]
  apply Finset.sum_congr rfl
  intro j _
  rw [powers_val]
  change mark (label g j) * conj (mark (label g (j + s))) = mark _
  rw [mark_conj, ← mark_add, label_add h]
  congr 1
  ring

theorem repeated (h : orderOf g = p - 1) (relabel : identifies g) : cyclicPair g := by
  have a := total h
  refine ⟨ZMod.card _, even_two_mul p, ?_, a, ?_, ?_, relabel⟩
  · intro j
    change mark (label g j) ^ (2 * p) = 1
    rw [Nat.mul_comm, pow_mul, mark_power, one_pow]
  · rw [a]
    norm_num [parameters]
  · intro s hs
    have value := (shift h s).trans (punctured _ (sub_ne_zero.mpr (label_ne_one h hs).symm))
    exact ⟨shift h s, value, by rw [value]; norm_num⟩

end BHInversionBorder
end
