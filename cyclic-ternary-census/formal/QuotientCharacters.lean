module

public import CensusStatements
public import NativeCorrelation

public section

namespace Census

/-- Pooled power at any nonprincipal unitary character of the cyclic time group. -/
theorem pair_fieldPower {n p : ℕ} [NeZero n] (a b : Word n) (z : ModEisenstein p)
    (pair : Pair a b) (hn : z ^ n = 1) (hu : z * star z = 1)
    (hs : (∑ j : ZMod n, z ^ j.val) = 0) :
    fieldPower a z + fieldPower b z = 2 * (n + 1 : ZMod p) := by
  have hc (j s : ZMod n) : z^j.val * star (z^(j+s).val) = star (z^s.val) := by
    have ha : z^(j+s).val = z^j.val * z^s.val := by
      rw [ZMod.val_add, ← pow_eq_pow_mod _ hn, pow_add]
    rw [ha, star_mul, star_pow, star_pow]
    calc
      _ = (z^j.val * star z^j.val) * star z^s.val := by ring
      _ = _ := by rw [← mul_pow, hu, one_pow, one_mul]
  have identity := TernaryMate.pooled_norm ((TernaryMate.native_iff a b).mpr pair)
    (fun j => z ^ j.val) hc (by simp) hs
  simpa only [ZMod.card, fieldPower, TernaryMate.eval, TernaryMate.letter] using identity

private def rejected {n p : ℕ} [NeZero n] (q : ℕ × ℕ)
    (z : ModEisenstein p) (u : ℕ) : Bool :=
  decide (fieldPower (digits (n := n) q.1) (z^u) +
    fieldPower (digits (n := n) q.2) (z^u) ≠ 2*(n+1 : ZMod p))

private theorem fifty :
    residuePairs.all (fun q => [1, 3, 7, 9].all (rejected (n := 50) q tenRoot)) = true := by
  decide +kernel

private theorem fiftySix :
    realResidues.all (fun q => [1, 3, 5, 7].all (rejected (n := 56) q eightRoot)) = true := by
  decide +kernel

theorem quotientCharacters : QuotientCharacters := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q h u hu
    have bound : fieldPower (digits (n := 50) q.1) (tenRoot ^ u) +
        fieldPower (digits q.2) (tenRoot ^ u) ≠ 102 :=
      of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp fifty q h) u hu)
    exact bound
  · intro q h u hu
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp fiftySix q h) u hu)
  · intro a b hp
    exact pair_fieldPower a b tenRoot hp (by decide +kernel) (by decide) (by decide +kernel)
  · intro a b hp
    exact pair_fieldPower a b eightRoot hp (by decide +kernel) (by decide) (by decide +kernel)

theorem fiftyParityWitness : FiftyParityWitness := by
  simp only [FiftyParityWitness, List.forall_mem_cons, List.not_mem_nil, false_implies,
    forall_const, and_true, exactQuotient, congruentLags]
  decide +kernel

end Census
