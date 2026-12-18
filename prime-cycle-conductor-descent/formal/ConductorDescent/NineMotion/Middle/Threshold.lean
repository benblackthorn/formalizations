module

public import ConductorDescent.NineMotion.Middle.Linear

/-!
# Checking the two inequalities for a single coordinate

For each key the shifted coordinate is the absolute slope plus
an even number from zero through ten. Test both inequalities
at the same candidate and keep the union over those six choices.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Scan

open OddCatalog Lanes

section

variable (n w z i : ℕ)

/-- The chosen side of the pair of inequalities before adding the step term. -/
@[expose] def side (t : Bool) := small (fun x =>
  if t then 11860560*(stripe n w : ℤ)+3725443*sizes n w z x - charge n w z x
  else 37626880*(stripe n w : ℤ)-3730963*sizes n w z x - 512*billAll n w z + charge n w z x) i

/-- Flag the words passing both inequalities for step s. -/
@[expose] def tryStep (s : ℕ) :=
  signs n w (side n w z i true + 7450886*s*stripe n w) &&&
    signs n w (side n w z i false - 7461926*s*stripe n w)

/-- Allow any step from zero up to but excluding s. -/
@[expose] def good : ℕ → ℕ
  | 0 => 0
  | s+1 => good s ||| tryStep n w z i s

/-- Combine the total cost bound with the first j coordinate checks. -/
@[expose] def pass (n w z : ℕ) : ℕ → ℕ
  | 0 => signs n w (96140*(stripe n w : ℤ)-billAll n w z)
  | j+1 => pass n w z j &&& good n w z j 6

end

variable {n w i s r : ℕ}

private theorem try_bit (hw : 32 ≤ w) (z : ℕ) (hi : i < 14) (hs : s < 6) (hr : r < n) :
    (tryStep n w z i s).testBit (r*w) = true ↔
      let x := |slope (item w z r) i| + 2*s
      tagDue (item w z r) i ≤ 11860560 + 3725443*x ∧
      512 * sumDue (item w z r) - tagDue (item w z r) i ≤ 37626880 - 3730963*x := by
  have hp : 0 < w := by omega
  have := wide hw
  simp only [tryStep,side,small_eq,ite_true,Bool.false_eq_true,ite_false,
    stripe_word _ hp,sizes_word hw z hi,charge_word hw,bill_word hw z,
    times,minus,plus,mul_one,Nat.testBit_and,Bool.and_eq_true]
  rw [check_bit hp _ hr,check_bit hp _ hr]
  · omega
  all_goals
    intro j _
    have := slope_abs (item w z j) i
    have := abs_nonneg (slope (item w z j) i)
    have := tag_range (item w z j) hi
    have := sum_range_due (item w z j)
    dsimp only
    omega

private theorem good_bit (hw : 32 ≤ w) (z : ℕ) (hi : i < 14) (hr : r < n) (hs : s ≤ 6) :
    (good n w z i s).testBit (r*w) = true ↔
      ∃ a : ℕ, a < s ∧
        let x := |slope (item w z r) i| + 2*a
        tagDue (item w z r) i ≤ 11860560 + 3725443*x ∧
        512 * sumDue (item w z r) - tagDue (item w z r) i ≤ 37626880 - 3730963*x := by
  induction s with
  | zero => simp [good]
  | succ s ih =>
    rw [good,Nat.testBit_or,Bool.or_eq_true,ih (by omega),try_bit hw _ hi (by omega) hr]
    constructor
    · rintro (⟨a,ha,h⟩|h)
      · exact ⟨a,by omega,h⟩
      exact ⟨s,by omega,h⟩
    rintro ⟨a,ha,h⟩
    rcases (Nat.le_of_lt_succ ha).eq_or_lt with rfl|hh
    · exact .inr h
    exact .inl ⟨a,hh,h⟩

theorem pass_bit (hw : 32 ≤ w) (z : ℕ) (hr : r < n) (hi : i ≤ 14) :
    (pass n w z i).testBit (r*w) = true ↔
      sumDue (item w z r) ≤ 96140 ∧ ∀ j < i, validAt (item w z r) j := by
  have hp : 0 < w := by omega
  induction i with
  | zero =>
    rw [pass,bill_word hw,stripe_word _ hp,times,minus,check_bit hp _ hr]
    · simp
    intro j _
    have := sum_range_due (item w z j)
    have := wide hw
    dsimp
    omega
  | succ i ih =>
    have he := ih (Nat.le_of_succ_le hi)
    have ht := good_bit hw z (show i < 14 by omega) hr (le_refl 6)
    rw [pass,Nat.testBit_and,Bool.and_eq_true]
    refine (and_congr he ht).trans ?_
    rw [and_assoc]
    exact and_congr_right fun _ => (Nat.forall_lt_succ_right).symm

end ConductorDescent.NineMotion.Middle.Scan
