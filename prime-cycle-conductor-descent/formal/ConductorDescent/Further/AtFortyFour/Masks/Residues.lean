module

public import ConductorDescent.Further.AtFortyFour.Masks.Extension

/-!
# Choosing the orbit of frequencies

The six-set has a threefold overlap with each nontrivial shift.
It therefore kills at least one of a pair of opposite frequencies.
On that choice the trace of a wave is minus the indicator of the six-set.
-/

public section

namespace ConductorDescent.FortyFour

open Finset

/-- The position group of one fibre, with addition modulo eleven. -/
abbrev J := ZMod 11

/-- The five nonzero quadratic residues modulo eleven. -/
@[expose]
def residues : Finset J := {1,3,4,5,9}

/-- The six-set `D` consisting of zero and the five nonzero squares modulo eleven. -/
@[expose]
def six : Finset J := insert 0 residues

private theorem overlap (j : J) :
    3 ∣ ((six ×ˢ six).filter fun z => z.1 - z.2 = j).card := by
  revert j
  decide +kernel

namespace Frequency

/-- The transform of the six-set indicator vanishes at this frequency. -/
@[expose]
def Kills (w : Frequency) := ∑ a ∈ six, w.wave a = 0

theorem side (w : Frequency) : w.Kills ∨ w.reflect.Kills := by
  apply mul_eq_zero.mp
  change (∑ a ∈ six, w.wave a) * (∑ b ∈ six, w.wave (-b)) = 0
  rw [sum_mul_sum]
  simp_rw [← w.add, ← sub_eq_add_neg]
  rw [← sum_product', ← sum_fiberwise _ (fun z : J × J => z.1 - z.2)]
  refine sum_eq_zero fun j _ => ?_
  rw [sum_eq_card_nsmul (b := w.wave j) (fun z hz =>
    congrArg w.wave (mem_filter.mp hz).2), nsmul_eq_mul]
  obtain ⟨k, hk⟩ := overlap j
  rw [hk, Nat.cast_mul, CharP.cast_eq_zero E 3, zero_mul, zero_mul]

theorem chosen : ∃ w : Frequency, w.Kills := by
  obtain ⟨w⟩ := exists_wave
  rcases side w with h | h
  · exact ⟨w, h⟩
  exact ⟨_, h⟩

private theorem reflected_sum (w : Frequency) (h : w.Kills) :
    ∑ a ∈ residues, w.wave (-a) = 0 := by
  have dis : Disjoint six (residues.image Neg.neg) := by decide
  have cover : six ∪ residues.image Neg.neg = univ := by decide
  have s := w.sum_zero
  rw [← cover, sum_union dis, show ∑ a ∈ six, w.wave a = 0 from h, zero_add,
    sum_image (Function.Injective.injOn neg_injective)] at s
  exact s

private theorem under_residue (j : J) (h : j ∈ residues) :
    residues.image (fun a => a*j) = residues := by
  revert j
  decide +kernel

private theorem under_other (j : J) (h : j ∉ six) :
    residues.image (fun a => a*j) = residues.image Neg.neg := by
  revert j
  decide +kernel

theorem trace (w : Frequency) (h : w.Kills) (j : J) :
    ∑ a ∈ residues, w.wave (a*j) = if j ∈ six then -1 else 0 := by
  by_cases z : j = 0
  · subst j
    rw [ite_eq_left (by decide : (0 : J) ∈ six)]
    simp only [mul_zero, w.zero, sum_const, nsmul_eq_mul, mul_one,
      show residues.card = 5 from rfl]
    simpa only [map_natCast, map_neg, map_one] using congrArg embed
      (by decide : (↑(5 : ℕ) : ZMod 3) = -1)
  have dis : (0 : J) ∉ residues := by decide
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  rw [← sum_image (f := w.wave) (Function.Injective.injOn (mul_left_injective₀ z))]
  by_cases mem : j ∈ six
  · rw [ite_eq_left mem, under_residue j ((mem_insert.mp mem).resolve_left z)]
    unfold Kills six at h
    rw [sum_insert dis, w.zero] at h
    exact eq_neg_of_add_eq_zero_right h
  rw [ite_eq_right mem, under_other j mem, sum_image (Function.Injective.injOn neg_injective)]
  exact reflected_sum w h

end Frequency

end ConductorDescent.FortyFour
