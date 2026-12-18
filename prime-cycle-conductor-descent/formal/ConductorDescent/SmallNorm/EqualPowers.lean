module

public import ConductorDescent.Boundary.Shortage
import ConductorDescent.Interval.Alphabet

/-!
# Recovering the number of terms on three labels

Unit powers preserve equal sums of roots. If both lists use only
one and an inverse pair of labels, the sums of powers one, two and
three also determine the cardinality, by the cubic on those labels.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary

variable {k m : ℕ} {X Y : Multiset ℂ}

private theorem transport (hX : AllLetters k X)
    {σ : Subfield.closure (roots k) ≃+* Subfield.closure (roots k)}
    (action : ∀ z : Subfield.closure (roots k), (z : ℂ) ∈ roots k → (σ z : ℂ) = (z : ℂ) ^ m) :
    ∃ x : Subfield.closure (roots k), (x : ℂ) = X.sum ∧ (σ x : ℂ) = (X.map (· ^ m)).sum := by
  induction X using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons a R ih =>
    have ha := hX a (Multiset.mem_cons_self _ _)
    obtain ⟨x, hx, eq⟩ := ih fun z hz => hX z (Multiset.mem_cons.mpr (.inr hz))
    let y : Subfield.closure (roots k) := ⟨a, Subfield.subset_closure ha⟩
    have hy : (σ y : ℂ) = a ^ m := action y ha
    exact ⟨y + x, by simp [y, hx], by simp [hy, eq]⟩

/-- Equal sums of letters have equal sums of unit powers. -/
theorem equal_powers (hk : 0 < k) (hX : AllLetters k X) (hY : AllLetters k Y)
    (eq : X.sum = Y.sum) (cop : m.Coprime k) :
    (X.map (· ^ m)).sum = (Y.map (· ^ m)).sum := by
  obtain ⟨σ, _, _, action⟩ := alphabet_powers k m hk cop
  obtain ⟨x, hx, ex⟩ := transport hX action
  obtain ⟨y, hy, ey⟩ := transport hY action
  have same : x = y := Subtype.ext (hx.trans (eq.trans hy.symm))
  rw [← ex, ← ey, same]

/-- The base label and a conjugate pair, inverse to each other on the unit circle. -/
@[expose]
def ThreeLabels (η z : ℂ) : Prop := z = 1 ∨ z = η ∨ z = star η

private theorem cubic {η : ℂ} (unit : η * star η = 1) (labels : ∀ z ∈ X, ThreeLabels η z) :
    let c := 1 + η + star η
    (X.map (· ^ 3)).sum + c * X.sum - c * (X.map (· ^ 2)).sum = (X.card : ℂ) := by
  induction X using Multiset.induction_on with
  | empty => simp
  | cons a R ih =>
    have prev := ih fun z hz => labels z (Multiset.mem_cons.mpr (.inr hz))
    dsimp only at prev ⊢
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons,
      Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    rcases labels a (Multiset.mem_cons_self _ _) with e | e | e
    · rw [e]
      linear_combination prev
    · rw [e]
      linear_combination prev + (1 - η) * unit
    rw [e]
    linear_combination prev + (1 - star η) * unit

/-- A short alphabet of projected labels recovers the length from the sum
as soon as two and three are invertible exponents. -/
theorem three_labels_card (hk : 0 < k) (low : 3 < k.minFac)
    (hX : AllLetters k X) (hY : AllLetters k Y) (eq : X.sum = Y.sum)
    {η : ℂ} (unit : η * star η = 1) (lX : ∀ z ∈ X, ThreeLabels η z)
    (lY : ∀ z ∈ Y, ThreeLabels η z) : X.card = Y.card := by
  have cop (p : ℕ) (pp : p.Prime) (small : p ≤ 3) : p.Coprime k :=
    pp.coprime_iff_not_dvd.mpr fun dv => low.not_ge
      ((Nat.minFac_le_of_dvd pp.two_le dv).trans small)
  have two := equal_powers hk hX hY eq (cop _ Nat.prime_two (by decide))
  have three := equal_powers hk hX hY eq (cop _ Nat.prime_three le_rfl)
  apply Nat.cast_injective (R := ℂ)
  rw [← cubic unit lX, ← cubic unit lY, two, three, eq]

end ConductorDescent.SmallNorm
