module

public import Cyc22ProductEquations

public section

/- Read the chosen generators on an arbitrary commutative complex algebra.
   In the final gradient relation the Fourier labels occur as j*i. -/
noncomputable section
namespace Cyc22.LengthInterface.Cycle
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]

/-- Position component of an assignment to the three chart families. -/
@[expose] def readX (z : Slot → R) (i : G) : R := z (.inl i)
/-- Coordinate reciprocal component of a chart assignment. -/
@[expose] def readD (z : Slot → R) (i : G) : R := z (.inr (.inl i))
/-- Fourier reciprocal component of a chart assignment. -/
@[expose] def readT (z : Slot → R) (j : G) : R := z (.inr (.inr j))

theorem word_iff (v : G → R) :
    (∀ k, MvPolynomial.aeval v (wordRel k) = 0) ↔ WordOK v := by
  have full_eq : MvPolynomial.aeval v (wordRel 0) = (∏ i, v i) - 1 := by
    simp [wordRel]
  have short_eq (k : G) (hk : k ≠ 0) :
      MvPolynomial.aeval v (wordRel k) = ∑ i : G, run v i k.val := by
    simp only [wordRel, ite_eq_right hk, map_sum, map_prod, MvPolynomial.aeval_X, run]
  constructor
  · intro h
    exact ⟨sub_eq_zero.mp (full_eq.symm.trans (h 0)),
      fun k hk => (short_eq k hk).symm.trans (h k)⟩
  · intro h k
    by_cases hk : k = 0
    · rw [hk, full_eq, h.1, sub_self]
    exact (short_eq k hk).trans (h.2 k hk)

theorem eval_wave (q : ℂ) (z : Slot → R) (j : G) :
    MvPolynomial.aeval z (fourier q j) = ft q (readX z) j := by
  simp only [fourier, x, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    ft, ker, coeff, readX]

theorem eval_gradient (q : ℂ) (z : Slot → R) (i : Off) :
    MvPolynomial.aeval z (chartRel q central (.inr (.inr (.inr i)))) =
      ft q (readT z) i.val - readD z i.val := by
  have hc : central (.inl i) = -1 := rfl
  have hd (j : G) : central (.inr j) = 1 := rfl
  have he : (∑ j : G, ker q j i.val * readT z j) = ft q (readT z) i.val := by
    unfold ft
    apply Finset.sum_congr rfl
    intro j _
    rw [ker_symm q j i.val]
  rw [sub_eq_add_neg, add_comm (ft q (readT z) i.val), ← he]
  simp only [chartRel, hc, hd, dx, ty, one_mul, map_sum, map_add, map_mul,
    MvPolynomial.aeval_C, MvPolynomial.aeval_X, map_neg, map_one, neg_mul,
    ker, coeff, readD, readT]

theorem chart_iff (q : ℂ) (z : Slot → R) :
    (∀ j, MvPolynomial.aeval z (chartRel q central j) = 0) ↔
      ChartOK q (readX z) (readD z) (readT z) := by
  have ha : MvPolynomial.aeval z (chartRel q central (.inl ())) = readX z 0 - 1 := by
    simp only [chartRel, x, map_sub, MvPolynomial.aeval_X, map_one, readX]
  have hb (i : G) : MvPolynomial.aeval z (chartRel q central (.inr (.inl i))) =
      readX z i * readD z i - 1 := by
    simp only [chartRel, x, dx, map_sub, map_mul, MvPolynomial.aeval_X, map_one, readX, readD]
  have hc (j : G) : MvPolynomial.aeval z (chartRel q central (.inr (.inr (.inl j)))) =
      ft q (readX z) j * readT z j - 1 := by
    simp only [chartRel, ty, map_sub, map_mul, eval_wave, MvPolynomial.aeval_X, map_one, readT]
  constructor
  · intro h
    refine ⟨sub_eq_zero.mp (ha.symm.trans (h _)), ?_, ?_, ?_⟩
    · intro i
      exact sub_eq_zero.mp ((hb i).symm.trans (h _))
    · intro j
      exact sub_eq_zero.mp ((hc j).symm.trans (h _))
    · intro i hi
      exact sub_eq_zero.mp ((eval_gradient q z ⟨i, hi⟩).symm.trans (h _))
  · rintro ⟨h0, hd, ht, hg⟩ (⟨⟩ | (i | (j | k)))
    · rw [ha, h0, sub_self]
    · rw [hb, hd, sub_self]
    · rw [hc, ht, sub_self]
    · rw [eval_gradient, hg k.val k.property, sub_self]

end Cyc22.LengthInterface.Cycle
end
