module

public import ConductorDescent.Census24.OddColumns
import Mathlib.Algebra.Field.ZMod

/-!
# A marked digit supplies the missing pivot

Leave site one in the second row free. For every other site
verify a relation to that site. In the second row each such
relation at projected digit one has a unit coefficient on the
free site. The mark gives a zero somewhere at this digit, so
the free site and then all the others must vanish.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

namespace Linear

/-- Packed coefficients for one site, with a spare slot for the free site. -/
@[expose]
def row (cs : List ℕ) (r : Bool) (i : ZMod 24) : ℕ :=
  cs.getD (if r then i.val+24 else i.val) 0

/-- Isolate the indicated site outside the single free column. -/
@[expose]
def correct (p : Census.Words) (c : ℕ) (r : Bool) (k : ZMod 24) : Prop :=
  (∀ i, coeff p c false i = if r = false ∧ i = k then 1 else 0) ∧
  (∀ i, i ≠ 1 → coeff p c true i = if r = true ∧ i = k then 1 else 0) ∧
  (r = true → p.2 k = 1 → (coeff p c true 1).Coprime base)

instance (p : Census.Words) (c : ℕ) (r : Bool) (k : ZMod 24) :
    Decidable (correct p c r k) := by
  unfold correct
  infer_instance

/-- Every site other than the free site has a valid equation. -/
@[expose]
def check (p : Census.Words) (cs : List ℕ) : Prop :=
  ∀ k, correct p (row cs false k) false k ∧ (k ≠ 1 → correct p (row cs true k) true k)

instance (p : Census.Words) (cs : List ℕ) : Decidable (check p cs) := by
  unfold check
  infer_instance

variable {q : ℕ} {p : Census.Words} {a b : Assignment q} {c : ℕ} {k : ZMod 24}

private theorem first_sum {r : Bool} (h : correct p c r k) (a : Assignment q) :
    ∑ i, ↑(coeff p c false i) * a i = if r then 0 else a k := by
  cases r <;> simp [h.1]

private theorem last_sum {r : Bool} (h : correct p c r k) (hk : r = true → k ≠ 1)
    (b : Assignment q) :
    ∑ i, ↑(coeff p c true i) * b i =
      (if r then b k else 0) + ↑(coeff p c true 1) * b 1 := by
  have he (i : ZMod 24) : coeff p c true i =
      (if r = true ∧ i = k then 1 else 0) + (if i = 1 then coeff p c true 1 else 0) := by
    by_cases hi : i = 1
    · subst i
      have hn : ¬(r = true ∧ (1 : ZMod 24) = k) :=
        fun hn => (hk hn.1) hn.2.symm
      simp only [ite_eq_right hn, ite_true, zero_add]
    rw [h.2.1 i hi, ite_eq_right hi, add_zero]
  rw [sum_congr rfl (fun i _ => congrArg (fun v : ℕ => (v : ZMod q) * b i) (he i))]
  simp only [Nat.cast_add, add_mul, sum_add_distrib]
  cases r <;> simp

variable [Fact q.Prime]

theorem exact_of_check (hq : q ∣ base) {cs : List ℕ} (h : check p cs) : Exact q p := by
  intro a b hv
  have hh (i : ZMod 24) (hi : i ≠ 1) : b i + ↑(coeff p (row cs true i) true 1)*b 1 = 0 := by
    have ht := (h i).2 hi
    have he := valid hq hv (row cs true i)
    rw [first_sum ht, last_sum ht (fun _ => hi)] at he
    simpa only [ite_true, zero_add] using he
  have hz : b 1 = 0 := by
    obtain ⟨i,hd,hi⟩ := hv.right.mark 1 (by decide)
    by_cases he : i = 1
    · rwa [← he]
    have hc := (((h i).2 he).2.2 rfl hd).symm.of_dvd_left hq
    have hn : (↑(coeff p (row cs true i) true 1) : ZMod q) ≠ 0 :=
      fun e => (Nat.Prime.coprime_iff_not_dvd (Fact.out : q.Prime)).mp hc
        ((ZMod.natCast_eq_zero_iff _ _).mp e)
    have hp := hh i he
    rw [hi, zero_add] at hp
    exact (mul_eq_zero.mp hp).resolve_left hn
  constructor
  · funext i
    have he := valid hq hv (row cs false i)
    rw [first_sum (h i).1, last_sum (h i).1 (by simp)] at he
    simpa only [Bool.false_eq_true, ite_false, hz, mul_zero, add_zero, Pi.zero_apply] using he
  funext i
  by_cases hi : i = 1
  · exact hi ▸ hz
  simpa only [hz, mul_zero, add_zero, Pi.zero_apply] using hh i hi

end Linear

end ConductorDescent.Census24.OddLabels
