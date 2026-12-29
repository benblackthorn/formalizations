module

public import RFT41LogDirectWords
public import RFT41LogEliminateT

public section

/- Generator preimages are proved before descending the reverse map. -/
open scoped BigOperators
namespace CyclicLocalizationFragment.LogChart.DirectWords
noncomputable section

variable {n : ℕ} [NeZero n] {q : ℂ}

/-- Product of the initial letters preceding the selected position. -/
@[expose] def prefixZ (n : ℕ) [NeZero n] (i : G n) : Plain n :=
  Ratio.runProd (plainZ n) 0 i.val

/-- Product from the selected position through the last letter. -/
@[expose] def suffixZ (n : ℕ) [NeZero n] (i : G n) : Plain n :=
  Ratio.runProd (plainZ n) i (n - i.val)

/-- Chart entries reconstructed from prefix products, suffix products and their transform. -/
@[expose] def rebuilt (n : ℕ) [NeZero n] (q : ℂ) : Triples n (Plain n) :=
  Sum.elim (prefixZ n) (Sum.elim (suffixZ n) (forcedT q (suffixZ n)))

theorem word_image (hq : IsPrimitiveRoot q n) (i : G n) (h : ℕ) :
    forward hq (Ratio.runProd (plainZ n) i h) =
      X (tuple n q) (i + (h : G n)) * timeInv (tuple n q) i := by
  rw [← consecutive q i h]
  unfold Ratio.runProd
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro j _
  exact on_letter hq _

theorem pre_image (hq : IsPrimitiveRoot q n) (i : G n) :
    forward hq (prefixZ n i) = X (tuple n q) i := by
  have z := (open_iff q _).mp
    (live_solves (central n q) (origin n) 0 (signed_time n q) (central_balanced n q)).1
  have h : X (tuple n q) 0 * timeInv (tuple n q) 0 = 1 := z.2.1 0
  have e : X (tuple n q) 0 = 1 := z.1
  rw [e, one_mul] at h
  rw [prefixZ, word_image hq, zero_add, ZMod.natCast_zmod_val, h, mul_one]

theorem post_image (hq : IsPrimitiveRoot q n) (i : G n) :
    forward hq (suffixZ n i) = timeInv (tuple n q) i := by
  have e := congrArg (fun k : ℕ => (k : G n))
    (Nat.add_sub_of_le (Nat.le_of_lt (ZMod.val_lt i)))
  have z : i + ((n - i.val : ℕ) : G n) = 0 := by
    simpa only [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self] using e
  have base : X (tuple n q) 0 = 1 := at_a (0 : G n) (live (central n q) 0)
  rw [suffixZ, word_image hq, z, base, one_mul]

theorem frequency_image (hq : IsPrimitiveRoot q n) (j : G n) :
    forward hq (forcedT q (suffixZ n) j) = freqInv (tuple n q) j := by
  have s : solves (central n q) (origin n) (tuple n q) :=
    live_solves (central n q) (origin n) 0 (signed_time n q) (central_balanced n q)
  have h : freqInv (tuple n q) j - forcedT q (timeInv (tuple n q)) j = 0 :=
    ((triangle_iff hq _).mp s).2 (.inl (.inr j))
  rw [sub_eq_zero.mp h]
  simp only [forcedT, Labelled.backward, Labelled.ch, freqScale,
    map_mul, map_sum, (forward hq).commutes, post_image hq]

theorem rebuilt_image (hq : IsPrimitiveRoot q n) :
    forward hq ∘ rebuilt n q = tuple n q := by
  funext j
  rcases j with i | (i | j)
  · exact pre_image hq i
  · exact post_image hq i
  · exact frequency_image hq j

theorem live_image (hq : IsPrimitiveRoot q n) (j : Rest (0 : G n) ⊕ Mark n) :
    forward hq (trim 0 (rebuilt n q) j) = live (central n q) 0 j :=
  (congrFun (rebuilt_image hq) (embed (0 : G n) j)).trans
    (congrFun (trim_plug (0 : G n) (live (central n q) 0)) j)

/-- Substitution of reconstructed entries after removing the time-zero coordinate. -/
@[expose] def slotSubst (n : ℕ) [NeZero n] (q : ℂ) :
    Raw ℂ (Rest (0 : G n)) (Mark n) →ₐ[ℂ] Plain n :=
  MvPolynomial.aeval (trim 0 (rebuilt n q))

theorem substitute_comp (hq : IsPrimitiveRoot q n) :
    (forward hq).comp (slotSubst n q) =
      Ideal.Quotient.mkₐ ℂ (reducedIdeal (central n q) (0 : G n)) := by
  apply MvPolynomial.algHom_ext
  intro j
  change forward hq (MvPolynomial.aeval (trim 0 (rebuilt n q)) (MvPolynomial.X j)) =
    live (central n q) 0 j
  rw [MvPolynomial.aeval_X, live_image hq]

theorem forward_surjective (hq : IsPrimitiveRoot q n) :
    Function.Surjective (forward hq) := by
  intro y
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨slotSubst n q z, DFunLike.congr_fun (substitute_comp hq) z⟩

end
end CyclicLocalizationFragment.LogChart.DirectWords
