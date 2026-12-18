module

public import ConductorDescent.Applications.SoloEquations
public import ConductorDescent.Applications.RefinementDense

/-!
# Choosing five negative signs

On a row with all four codes, the high class in either
parity contains a positive multiple of five sites. For a
class with fifteen sites negate all its signs if necessary.
-/

public section

namespace ConductorDescent.Solo

open Motion Refinement DigitCheck

/-- Number of selected indices among the first i coordinates. -/
@[expose]
def count (M : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | i + 1 => count M i + (M i).toNat

/-- Selected parity class in time order. -/
@[expose]
def positions (U : Heights) (b : Bool) (i : ℕ) : Bool := chosen b (U (time i))

/-- Number of sites in a particular class. -/
@[expose]
def population (U : Heights) (b c : Bool) : ℕ :=
  count (fun i => positions U b i && (high (U (time i)) == c)) 29

theorem count_sum (M : ℕ → Bool) (n : ℕ) :
    count M n = ∑ i ∈ Finset.range n, (M i).toNat := by
  induction n with
  | zero => simp [count]
  | succ n ih => rw [count, ih, Finset.sum_range_succ]

variable {U V : Heights}

private theorem split (U : Heights) (b : Bool) :
    population U b false + population U b true = count (positions U b) 29 := by
  simp only [population, count_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases positions U b i <;> cases high (U (time i)) <;> decide

private theorem as_sum (U : Heights) (b c : Bool) :
    population U b c =
      ∑ i, (chosen b (U i) && (high (U i) == c)).toNat := by
  rw [← time_sum, population, count_sum]
  rfl

private theorem positive (h : Full U) (b c : Bool) : 0 < population U b c := by
  obtain ⟨j, hj⟩ := h ⟨b.toNat + 2 * c.toNat, by cases b <;> cases c <;> decide⟩
  rw [as_sum]
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨j, Finset.mem_univ _, ?_⟩
  have hl : low (U j) = b := by
    unfold low
    cases b <;> cases c <;> simp at hj ⊢ <;> omega
  have hh : high (U j) = c := by
    unfold high
    cases b <;> cases c <;> simp at hj ⊢ <;> omega
  simp [chosen, hl, hh]

private theorem multiple (hc : Counts 4 U V) (hu : FourCodes U) (b : Bool) :
    5 ∣ population U b true := by
  have he (i) : U i % 4 = U i := Int.emod_eq_of_lt (hu i).1 (hu i).2
  have hh := hc.first (fun x => (chosen b x && (high x == true)).toNat)
    (by cases b <;> decide)
  rw [as_sum]
  simpa only [he] using hh

theorem five (hu : FourCodes U) (hf : Full U) (hc : Counts 4 U V) (b : Bool)
    (hk : count (positions U b) 29 ≤ 10 ∨ count (positions U b) 29 = 15) :
    5 < count (positions U b) 29 ∧ ∃ e, population U b (!e) = 5 := by
  have hl := positive hf b false
  have hr := positive hf b true
  have ha := split U b
  have ht := multiple hc hu b
  constructor
  · omega
  by_cases hh : population U b true = 5
  · exact ⟨false, hh⟩
  by_cases he : count (positions U b) 29 = 15
  · exact ⟨true, by change population U b false = 5; omega⟩
  omega

end ConductorDescent.Solo
