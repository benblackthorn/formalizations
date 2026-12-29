module

public import RFT41LogDirectSurjection

public section

/- Reconstruction inside Plain. Product one supplies two-sided units;
   no evaluation at closed points or cancellation by nonzero divisors. -/
open scoped BigOperators
namespace CyclicLocalizationFragment.LogChart.DirectWords
noncomputable section

variable {n : ℕ} [NeZero n] {q : ℂ}

private theorem next_word (i : G n) (a : ℕ) :
    Ratio.runProd (plainZ n) i (a + 1) =
      Ratio.runProd (plainZ n) i a * plainZ n (i + (a : G n)) := by
  unfold Ratio.runProd
  rw [Finset.prod_range_succ]

private theorem concatenate (i : G n) (a b : ℕ) :
    Ratio.runProd (plainZ n) i (a + b) =
      Ratio.runProd (plainZ n) i a * Ratio.runProd (plainZ n) (i + (a : G n)) b := by
  induction b with
  | zero => simp [Ratio.runProd]
  | succ b ih =>
    rw [Nat.add_succ, next_word i (a+b), ih, next_word (i + (a : G n)) b,
      Nat.cast_add, add_assoc i, mul_assoc]

theorem prefix_zero (n : ℕ) [NeZero n] : prefixZ n 0 = 1 := by
  simp [prefixZ, Ratio.runProd]

private theorem whole (n : ℕ) [NeZero n] : Ratio.runProd (plainZ n) 0 n = 1 := by
  have h := plain_rel (0 : G n)
  rw [words, ite_eq_left rfl, sub_eq_zero] at h
  rw [full_word, h]

theorem prefix_suffix (i : G n) : prefixZ n i * suffixZ n i = 1 := by
  have e := concatenate (0 : G n) i.val (n - i.val)
  rw [Nat.add_sub_of_le (Nat.le_of_lt (ZMod.val_lt i)), whole,
    zero_add, ZMod.natCast_zmod_val] at e
  exact e.symm

theorem prefix_next (i : G n) :
    prefixZ n (i + 1) = prefixZ n i * plainZ n i := by
  have step : Ratio.runProd (plainZ n) 0 (i.val + 1) =
      prefixZ n i * plainZ n i := by
    rw [next_word, zero_add, ZMod.natCast_zmod_val]; rfl
  refine Eq.trans ?_ step
  have add : i + 1 = ((i.val + 1 : ℕ) : G n) := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  rw [add]
  have le : i.val + 1 ≤ n := ZMod.val_lt i
  rcases lt_or_eq_of_le le with lt | eq
  · rw [prefixZ, ZMod.val_natCast, Nat.mod_eq_of_lt lt]
  · rw [eq, ZMod.natCast_self, prefix_zero, whole]

theorem interval (i : G n) (h : ℕ) :
    prefixZ n (i + (h : G n)) * suffixZ n i = Ratio.runProd (plainZ n) i h := by
  induction h with
  | zero =>
    simp only [Nat.cast_zero, add_zero, prefix_suffix, Ratio.runProd,
      Finset.range_zero, Finset.prod_empty]
  | succ h ih =>
    rw [Nat.cast_succ, ← add_assoc, prefix_next, next_word, ← ih]
    ac_rfl

theorem lags_zero (k : G n) : lags (prefixZ n) (suffixZ n) k = 0 := by
  by_cases hk : k = 0
  · simp only [lags, Labelled.dephase, ite_eq_left hk]
  have z := plain_rel k
  rw [words, ite_eq_right hk] at z
  simp only [lags, Labelled.dephase, ite_eq_right hk, Labelled.lag]
  refine Eq.trans ?_ z
  apply Finset.sum_congr rfl
  intro i _
  rw [← interval i k.val, ZMod.natCast_zmod_val]; ac_rfl

theorem rebuilt_solves (hq : IsPrimitiveRoot q n) :
    solves (central n q) (origin n) (rebuilt n q) := by
  rw [triangle_iff hq]
  refine ⟨prefix_zero n, ?_⟩
  rintro ((i | j) | k)
  · exact sub_eq_zero.mpr (prefix_suffix i)
  · exact sub_self (forcedT q (suffixZ n) j)
  · exact lags_zero k

theorem plug_rebuilt (n : ℕ) [NeZero n] (q : ℂ) :
    plug (0 : G n) (trim 0 (rebuilt n q)) = rebuilt n q :=
  plug_trim 0 (rebuilt n q) (prefix_zero n)

theorem relation_kernel (hq : IsPrimitiveRoot q n) :
    reducedIdeal (central n q) (0 : G n) ≤ RingHom.ker (slotSubst n q).toRingHom := by
  have ev : slotSubst n q ∘ vars ℂ (Rest (0 : G n)) (Mark n) =
      trim 0 (rebuilt n q) := by
    funext j
    change MvPolynomial.aeval (trim 0 (rebuilt n q)) (MvPolynomial.X j) = _
    rw [MvPolynomial.aeval_X]
  have h : ∀ k, reduced (central n q) 0 (trim 0 (rebuilt n q)) k = 0 := by
    apply (reduced_iff (central n q) (origin n) 0 (signed_time n q)
      (central_balanced n q) _).mpr
    rw [plug_rebuilt]
    exact rebuilt_solves hq
  unfold reducedIdeal equations
  apply Ideal.span_le.mpr
  rintro _ ⟨k, rfl⟩
  change slotSubst n q (reduced (central n q) 0 (vars ℂ (Rest (0 : G n)) (Mark n)) k) = 0
  rw [map_reduced, ev, h]

/-- Substitution of reconstructed chart entries into the direct word algebra. -/
def backward (hq : IsPrimitiveRoot q n) : TimeZero n q →ₐ[ℂ] Plain n :=
  Ideal.Quotient.liftₐ _ (slotSubst n q) (fun _ hx => relation_kernel hq hx)

theorem back_live (hq : IsPrimitiveRoot q n) :
    backward hq ∘ live (central n q) 0 = trim 0 (rebuilt n q) := by
  funext j
  change MvPolynomial.aeval (trim 0 (rebuilt n q)) (MvPolynomial.X j) = _
  rw [MvPolynomial.aeval_X]

theorem back_tuple (hq : IsPrimitiveRoot q n) :
    backward hq ∘ tuple n q = rebuilt n q := by
  unfold tuple
  rw [plug_map, back_live hq, plug_rebuilt]

theorem back_slots (hq : IsPrimitiveRoot q n) :
    (∀ i, backward hq (X (tuple n q) i) = prefixZ n i) ∧
    (∀ i, backward hq (timeInv (tuple n q) i) = suffixZ n i) ∧
    (∀ j, backward hq (freqInv (tuple n q) j) = forcedT q (suffixZ n) j) :=
  ⟨fun i => congrFun (back_tuple hq) (.inl i),
   fun i => congrFun (back_tuple hq) (.inr (.inl i)),
   fun j => congrFun (back_tuple hq) (.inr (.inr j))⟩

theorem letter_retract (hq : IsPrimitiveRoot q n) (i : G n) :
    backward hq (forward hq (plainZ n i)) = plainZ n i := by
  rw [on_letter, map_mul, (back_slots hq).1, (back_slots hq).2.1, prefix_next,
    mul_comm (prefixZ n i), mul_assoc, prefix_suffix, mul_one]

theorem left_inverse (hq : IsPrimitiveRoot q n) :
    Function.LeftInverse (backward hq) (forward hq) := by
  have h : (backward hq).comp ((forward hq).comp (plainπ n)) = plainπ n := by
    apply MvPolynomial.algHom_ext
    intro i
    exact letter_retract hq i
  intro x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact DFunLike.congr_fun h p

theorem right_inverse (hq : IsPrimitiveRoot q n) :
    Function.RightInverse (backward hq) (forward hq) := by
  intro y
  obtain ⟨x, rfl⟩ := forward_surjective hq y
  exact congrArg (forward hq) (left_inverse hq x)

/-- Direct equivalence of the word algebra and the reduced time-zero chart. -/
@[expose] def directEquiv (hq : IsPrimitiveRoot q n) : Plain n ≃ₐ[ℂ] TimeZero n q where
  toFun := forward hq
  invFun := backward hq
  left_inv := left_inverse hq
  right_inv := right_inverse hq
  map_mul' := map_mul (forward hq)
  map_add' := map_add (forward hq)
  map_smul' := map_smul (forward hq)

end
end CyclicLocalizationFragment.LogChart.DirectWords
