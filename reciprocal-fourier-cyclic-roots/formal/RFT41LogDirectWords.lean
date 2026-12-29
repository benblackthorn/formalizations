module

public import RFT41LogZero
public import RFT41LogProduct

public section

/- Direct generator map on the two authored quotients. No conversion
   through cyclicLagEquiv, no reverse-map or printed-owner premise. -/
open scoped BigOperators
namespace CyclicLocalizationFragment.LogChart.DirectWords
noncomputable section

variable {n : ℕ} [NeZero n] {q : ℂ}

/-- Universal reduced chart tuple with the fixed coordinate restored. -/
@[expose] def tuple (n : ℕ) [NeZero n] (q : ℂ) : Triples n (TimeZero n q) :=
  plug (0 : G n) (live (central n q) 0)

/-- Ratio of two successive time entries. -/
@[expose] def adjacent (n : ℕ) [NeZero n] (q : ℂ) (i : G n) : TimeZero n q :=
  X (tuple n q) (i + 1) * timeInv (tuple n q) i

private theorem at_solution (n : ℕ) [NeZero n] (q : ℂ) :
    solves (central n q) (origin n) (tuple n q) :=
  live_solves (central n q) (origin n) 0 (signed_time n q) (central_balanced n q)

private theorem unit_slot (q : ℂ) (i : G n) :
    X (tuple n q) i * timeInv (tuple n q) i = 1 :=
  ((open_iff q _).mp (at_solution n q).1).2.1 i

theorem consecutive (q : ℂ) (i : G n) (h : ℕ) :
    Ratio.runProd (adjacent n q) i h =
      X (tuple n q) (i + (h : G n)) * timeInv (tuple n q) i := by
  unfold Ratio.runProd
  induction h with
  | zero =>
    rw [Finset.range_zero, Finset.prod_empty, Nat.cast_zero, add_zero, unit_slot]
  | succ h ih =>
    rw [Finset.prod_range_succ, ih, Nat.cast_succ, ← add_assoc]
    let j := i + (h : G n)
    change (X (tuple n q) j * timeInv (tuple n q) i) *
        (X (tuple n q) (j + 1) * timeInv (tuple n q) j) =
      X (tuple n q) (j + 1) * timeInv (tuple n q) i
    calc
      _ = (X (tuple n q) j * timeInv (tuple n q) j) *
          (X (tuple n q) (j + 1) * timeInv (tuple n q) i) := by ac_rfl
      _ = _ := by rw [unit_slot, one_mul]

theorem product_one (n : ℕ) [NeZero n] (q : ℂ) :
    (∏ i, adjacent n q i) = 1 := by
  rw [← full_word (adjacent n q), consecutive, ZMod.natCast_self, add_zero, unit_slot]

theorem sum_zero (hq : IsPrimitiveRoot q n) (k : G n) (hk : k ≠ 0) :
    (∑ i, Ratio.runProd (adjacent n q) i k.val) = 0 := by
  have h := ((signed_iff hq _).mp (at_solution n q)).2 k
  simp only [lags, Labelled.dephase, ite_eq_right hk, Labelled.lag] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro i _
  rw [consecutive, ZMod.natCast_zmod_val]; ac_rfl

theorem all_relations (hq : IsPrimitiveRoot q n) (k : G n) :
    words (adjacent n q) k = 0 := by
  by_cases hk : k = 0
  · rw [words, ite_eq_left hk, product_one, sub_self]
  · rw [words, ite_eq_right hk, sum_zero hq k hk]

/-- Map from the word algebra to the time-zero chart by adjacent ratios. -/
def forward (hq : IsPrimitiveRoot q n) : Plain n →ₐ[ℂ] TimeZero n q := by
  let φ : PolyRaw n →ₐ[ℂ] TimeZero n q := MvPolynomial.aeval (adjacent n q)
  have ev : φ ∘ letters n = adjacent n q := by
    funext i
    simp [φ, letters]
  have h : equations (words (letters n)) ≤ RingHom.ker φ.toRingHom := by
    unfold equations
    apply Ideal.span_le.mpr
    rintro _ ⟨k, rfl⟩
    change φ (words (letters n) k) = 0
    rw [map_words, ev, all_relations hq]
  exact Ideal.Quotient.liftₐ _ φ (fun _ hx => h hx)

theorem on_letter (hq : IsPrimitiveRoot q n) (i : G n) :
    forward hq (plainZ n i) = X (tuple n q) (i + 1) * timeInv (tuple n q) i := by
  change MvPolynomial.aeval (adjacent n q) (MvPolynomial.X i) = adjacent n q i
  simp

end
end CyclicLocalizationFragment.LogChart.DirectWords
