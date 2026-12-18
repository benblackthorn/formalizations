module

public import ConductorDescent.Applications.TripleLinear

/-!
# Choosing each free sign assignment once

If a system has fewer than d free coordinates then set the
unused signs to plus one. The equations determine the remaining
entries by descending substitution.
-/

public section

namespace ConductorDescent.Triples

open DigitCheck

open Refinement

variable {w p a d k : ℕ} {T : Part}

theorem prelim (h : passes a w d k = true) : w * 2 ^ d ≤ OddCatalog.width ∧ k < 30 ∧
    OddCatalog.walk 30 (chunk a w) (fun _ => 1) 29 k &&& DigitCheck.mask w =
      DigitCheck.mask w ∧
    Plane.anyBit (tally w (pivot w 29 43 (equations a w)) 29) (d + 1) =
      DigitCheck.mask w ∧ missing a w = 0 := by
  simpa only [passes, Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq, and_assoc] using h

private theorem bounded (hp : p < w) (h : passes a w d k = true) :
    free w p (pivot w 29 43 (equations a w)) 29 ≤ d := by
  have he := (prelim h).2.2.2.1
  have hb := mask_bit hp
  rw [← he, Plane.anyBit_iff] at hb
  obtain ⟨j, hj, hh⟩ := hb
  exact ((tally_bit hp).mp hh).le.trans (Nat.le_of_lt_succ hj)

private theorem free_sign (h : Admits (seed (a + p)) T) (hp : p < w)
    (hm : missing a w = 0) {j : ℕ} (hj : j < 29)
    (hf : coeff w p j (pivot w 29 43 (equations a w) j) = 0) :
    signed (seed (a + p)) T j = 1 ∨ signed (seed (a + p)) T j = -1 := by
  have hh : (missing a w).testBit p = false := by rw [hm, Nat.zero_testBit]
  have hs : (j : ZMod 29) ∉ seed (a + p) := by
    intro he
    apply Bool.eq_false_iff.mp hh
    refine Plane.anyBit_iff.mpr ⟨j, hj, ?_⟩
    have hz : (hit w (pivot w 29 43 (equations a w)) j).testBit p = false :=
      Bool.eq_false_iff.mpr (mt hit_bit.mp (not_not.mpr hf))
    rw [Nat.testBit_and, Nat.testBit_xor, (chunk_site a hp hj).mpr he, mask_bit hp, hz]
    rfl
  rw [h.sign, ite_eq_right hs]
  split <;> simp

private theorem no_extra {P : ℕ → Lanes} {o : ℕ} (hp : p < w) (ho : o < 2 ^ d)
    (h : ∀ j < d, free w p P 29 ≤ j → coeff w p o (signs w d j) = 1) :
    (excess w d P).testBit (o * w + p) = false := by
  rw [Bool.eq_false_iff, ne_eq, excess, Plane.anyBit_iff]
  rintro ⟨j, hj, he⟩
  rw [Nat.testBit_and, Bool.and_eq_true, repeat_bit hp ho, Plane.anyBit_iff] at he
  obtain ⟨⟨t, ht, hh⟩, hn⟩ := he
  have hx := h j hj (((tally_bit hp).mp hh).le.trans (Nat.le_of_lt_succ ht))
  rw [coeff, Lanes.atBit, hn] at hx
  exact (by decide : ∀ z t, value z t true ≠ 1) _ _ hx

theorem Admits.recover (h : Admits (seed (a + p)) T) (hp : p < w)
    (hs : passes a w d k = true) :
    ∃ o < 2 ^ d,
      (excess w d (pivot w 29 43 (equations a w))).testBit (o * w + p) = false ∧
      ∀ i < 29, coeff w p o (vector a w d i) = signed (seed (a + p)) T i := by
  let P := pivot w 29 43 (equations a w)
  let x : Word := fun i => signed (seed (a + p)) T i
  have hd := bounded hp hs
  obtain ⟨z, hz⟩ := assign w p 29 P x
  obtain ⟨o, ho, ht⟩ := covers_signs hp (fun j => if j < free w p P 29 then z j else 1) d
  let y := fun j => coeff w p o (signs w d j)
  refine ⟨o, ho, no_extra hp ho ?_, ?_⟩
  · intro j hj hh
    rw [ht j hj, ite_eq_right hh.not_gt, ite_eq_left rfl]
  have hy : Assigned w p 29 P x y := by
    intro j hj hz'
    have hh := free_lt hj hz'
    rw [show y (free w p P j) = _ from ht _ (hh.trans_le hd), ite_eq_left hh, hz _ hj hz']
    rcases free_sign h hp (prelim hs).2.2.2.2 hj hz' with hx | hx
    · rw [show x j = 1 from hx, ite_eq_left rfl]
    rw [show x j = -1 from hx]
    decide
  have hb (t : ℕ) (ht' : t ≤ 29) : ∀ i < 29,
      score w p d (back w 29 d P t i) y =
        if i + t < 29 then 0 else x i := by
    induction t with
    | zero =>
      intro i hi
      rw [back, score_blank, Nat.add_zero, ite_eq_left hi]
    | succ t ih =>
      intro i hi
      rw [back]
      by_cases hx : i = 29 - 1 - t
      · rw [ite_eq_left hx, ite_eq_right (show ¬i + (t + 1) < 29 by omega),
          score_select hp, ← hx]
        split
        · rename_i hh
          apply (h.solve hp).substitute hp hi (hit_bit.mp hh)
          intro l hl
          rw [ih (by omega) l hl]
          split <;> split <;> first | rfl | omega
        rename_i hh
        exact hy.unit hp hd hi (not_not.mp (mt hit_bit.mpr hh))
      rw [ite_eq_right hx, ih (by omega) i hi]
      split <;> split <;> first | rfl | omega
  intro i hi
  have he := (hb 29 le_rfl i hi).trans (ite_eq_right (by omega))
  apply Eq.trans _ he
  rw [vector, OddCatalog.small_eq, coeff, at_total, score]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [at_times, ← coeff, coeff_broadcast hp ho, at_get]
  rfl

end ConductorDescent.Triples
