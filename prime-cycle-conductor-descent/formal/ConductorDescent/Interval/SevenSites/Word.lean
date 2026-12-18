module

public import ConductorDescent.Interval.BinaryHeights
import Mathlib.Tactic.FinCases

/-!
# Reading two binary rows on the seven sites

The set of plus signs is a translate of {1,2,4} or its negative.
Reversing the sites and the heights together preserves the oriented
lag sums. We use the same sign row for the two readings.
-/

public section

namespace ConductorDescent.Interval.SevenSites

/-- A time in the cyclic row of length seven. -/
abbrev Site := ZMod 7
/-- A height reduced modulo five. -/
abbrev Digit := ZMod 5
/-- A sign at each site, with true for a minus sign. -/
abbrev Signs := Site → Bool
/-- A height digit at each of the seven sites. -/
abbrev Word := Site → Digit

/-- True for the four minus signs. -/
@[expose] def base (i : Site) : Bool := decide (i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 4)

/-- A bit b denotes the sign (−1)^b. -/
@[expose] def weight (b : Bool) : ℤ := (-1)^b.toNat

/-- A short explicit sum for the finite test. -/
@[expose] def seven {R : Type} [Add R] (f : Site → R) : R :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6

theorem seven_eq {R : Type} [AddCommMonoid R] (f : Site → R) : seven f = ∑ i, f i := by
  have h : (Finset.univ : Finset Site) = {0,1,2,3,4,5,6} := by decide
  rw [h]
  simp (disch := decide) only [seven, Finset.sum_insert, Finset.sum_singleton, add_assoc]

/-- Signed count by height digit in base eight, including the added positive site. -/
@[expose] def stock (s : Signs) (u : Word) : ℤ :=
  1 + seven (fun i => weight (s i) * 8 ^ (u i).val)

/-- Signed count by directed digit difference in base sixteen with one correction. -/
@[expose] def lag (s : Signs) (u : Word) (t : Site) : ℤ :=
  1 + seven (fun i =>
    weight (s i != s (i + t)) * 16 ^ (u i - u (i + t)).val)

/-- Equality of opposite lag sums implies opposite scores. -/
@[expose] def score (s : Signs) (u : Word) : ℤ :=
  lag s u 1 + 1048576 * lag s u 2 + 1099511627776 * lag s u 3

/-- The positive sites form a translate of {1,2,4} or its negative. -/
@[expose] def Oriented (s : Signs) : Prop :=
  (∃ t, ∀ i, s (t + i) = base i) ∨ (∃ t, ∀ i, s (t - i) = base i)

instance (s : Signs) : Decidable (Oriented s) := by unfold Oriented; infer_instance

private def Entry (s : Signs) : Prop :=
  let v := score s 0
  stock s 0 = 0 → (Oriented s ∧ v = 0) ∨
    v = 4 * (1 - 1099511627776) ∨ v = 4 * (1099511627776 - 1048576) ∨
    v = 4 * (1048576 - 1)

private instance (s : Signs) : Decidable (Entry s) := by unfold Entry; infer_instance

private def line (a b c d e f g : Bool) : Signs := ![a,b,c,d,e,f,g]

private theorem tested (s : Signs) : Entry s := by
  have h : ∀ a b c d e f g : Bool, Entry (line a b c d e f g) := by
    decide +kernel
  have e : line (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) = s := by
    funext i
    fin_cases i <;> rfl
  exact e ▸ h (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6)

theorem oriented {a b : Signs} (ha : stock a 0 = 0) (hb : stock b 0 = 0)
    (hs : score a 0 + score b 0 = 0) : Oriented a ∧ Oriented b := by
  have h := tested a ha
  have k := tested b hb
  rcases h with h|h|h|h <;> rcases k with k|k|k|k
  · exact ⟨h.1,k.1⟩
  all_goals omega

end ConductorDescent.Interval.SevenSites
