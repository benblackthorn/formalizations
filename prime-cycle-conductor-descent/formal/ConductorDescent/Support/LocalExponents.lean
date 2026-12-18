module

public import ConductorDescent.Statements.SmithSteps
import ConductorDescent.Further.Matrix.Bound

/-!
# The two separate comparison lattices

When no comparison meets both sets of coordinates, the target
splits into two blocks. A zero row may go on either side.
-/

public section

namespace ConductorDescent

open Further.Minors Matrix
open scoped Classical

variable {l n d : ℕ} {M : Comparisons (l + 1) n} {y : Fin n → ℤ}

private theorem both_images :
    InComparisonImage M y ↔ ∃ u v : Fin l → ℤ,
      ∀ i, part M false i ⬝ᵥ u + part M true i ⬝ᵥ v = y i := by
  constructor
  · rintro ⟨x, h, e⟩
    refine ⟨x false ∘ Fin.succ, x true ∘ Fin.succ, fun i => ?_⟩
    rw [← both_parts]
    exact (original M i x h).trans (e i)
  rintro ⟨u, v, h⟩
  refine ⟨restore (Sum.elim u v), restored_zero _, fun i => ?_⟩
  rw [← original M i _ (restored_zero _), restored_columns, both_parts]
  exact h i

private theorem only_side (b c : Bool) (i : Fin n) :
    part (localComparisons M b) c i = if b = c then part M b i else 0 := by
  have cut (e : Incidence (l + 1)) :
      side c (localIncidence b e) = if b = c then side b e else 0 := by
    obtain ⟨s, x, y⟩ := e
    cases s <;> cases b <;> cases c <;> simp [localIncidence, side]
  simp only [localComparisons, part, cut]
  split <;> simp

private theorem one_image {b : Bool} :
    InComparisonImage (localComparisons M b) y ↔ ∃ u : Fin l → ℤ,
      ∀ i, part M b i ⬝ᵥ u = y i := by
  rw [both_images]
  cases b <;> simp [only_side]

private def keep (M : Comparisons (l + 1) n) (b : Bool) (i : Fin n) : Prop :=
  if b then part M false i = 0 else part M false i ≠ 0

private theorem viewed (no : ¬ HasCross M) (b : Bool) (im : InComparisonImage M y) :
    InComparisonImage (localComparisons M b) (fun i => if keep M b i then y i else 0) := by
  obtain ⟨u, v, hv⟩ := both_images.mp im
  refine one_image.mpr ⟨if b then v else u, fun i => ?_⟩
  by_cases hi : part M false i = 0
  · cases b <;> simp [keep, ← hv, hi]
  have none := (no_cross no i).resolve_left hi
  cases b <;> simp [keep, ← hv, hi, none]

private theorem one_kill (no : ¬ HasCross M) (b : Bool) (kill : KillsComparisonTorsion M d) :
    KillsComparisonTorsion (localComparisons M b) d := by
  rintro y ⟨a, pos, ha⟩
  obtain ⟨u, hu⟩ := one_image.mp ha
  have ext : InComparisonImage M (fun i => (a : ℤ) * y i) := by
    cases b
    · exact both_images.mpr ⟨u, 0, by simpa using hu⟩
    exact both_images.mpr ⟨0, u, by simpa using hu⟩
  have localEq := viewed no b (kill y ⟨a, pos, ext⟩)
  refine Eq.mp (congrArg (InComparisonImage (localComparisons M b)) ?_) localEq
  funext i
  split
  · rfl
  next missing =>
    have zero : part M b i = 0 := by
      cases b <;> simp [keep] at missing
      · exact missing
      exact (no_cross no i).resolve_left missing
    have eq := hu i
    rw [zero, zero_dotProduct] at eq
    rw [(mul_eq_zero.mp eq.symm).resolve_left (Nat.cast_ne_zero.mpr pos.ne'), mul_zero]

private theorem two_kill (no : ¬ HasCross M)
    (left : KillsComparisonTorsion (localComparisons M false) d)
    (right : KillsComparisonTorsion (localComparisons M true) d) : KillsComparisonTorsion M d := by
  rintro y ⟨a, pos, ha⟩
  have h (b : Bool) : InComparisonImage (localComparisons M b)
      (fun i => (a : ℤ) * (if keep M b i then y i else 0)) := by
    simpa only [mul_ite, mul_zero] using viewed no b ha
  obtain ⟨u, hu⟩ := one_image.mp (left _ ⟨a, pos, h false⟩)
  obtain ⟨v, hv⟩ := one_image.mp (right _ ⟨a, pos, h true⟩)
  refine both_images.mpr ⟨u, v, fun i => ?_⟩
  rw [hu, hv]
  by_cases hz : part M false i = 0 <;> simp [keep, hz]

private theorem one_exponent (M : Comparisons (l + 1) n) (b : Bool) :
    ∃ e, IsSmithExponent (localComparisons M b) e ∧ e ≤ 2 ^ l := by
  obtain ⟨t, pos, bound, clears⟩ := side_bound M b
  have kill : KillsComparisonTorsion (localComparisons M b) t := by
    rintro y ⟨a, ha, mem⟩
    obtain ⟨u, hu⟩ := one_image.mp mem
    obtain ⟨v, hv⟩ := clears u a (fun i => ⟨y i, hu i⟩)
    refine one_image.mpr ⟨v, fun i => ?_⟩
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr ha.ne' : (a : ℤ) ≠ 0)
    rw [hv, hu, mul_left_comm]
  obtain ⟨e, h⟩ := minimal pos kill
  exact ⟨e, h, (h.2.2 t pos kill).trans bound⟩

private theorem kills_multiple {h e : ℕ} [NeZero h] {N : Comparisons h n}
    (kill : KillsComparisonTorsion N d) (dvd : d ∣ e) : KillsComparisonTorsion N e := by
  obtain ⟨a, rfl⟩ := dvd
  intro y hy
  simpa only [Nat.cast_mul, mul_assoc, mul_left_comm (a : ℤ)] using
    im_mul (kill y hy) (a : ℤ)

theorem local_exponents :
  ∀ (h n : ℕ) [NeZero h] (M : Comparisons h n), 2 ≤ h → ¬ HasCross M →
    let m := 2 ^ (h - 2)
    ∃ e : Bool → ℕ,
      (∀ b, IsSmithExponent (localComparisons M b) (e b) ∧ e b ≤ 2 * m ∧
        ∀ u : ℕ, Odd u → u ∣ e b → u ≤ 2 * m - 1) ∧
      IsSmithExponent M (Nat.lcm (e false) (e true)) ∧
      ∀ q a : ℕ, q.Prime → Odd q → 1 ≤ a → q ^ a ∣ Nat.lcm (e false) (e true) →
        (∃ b, q ^ a ∣ e b) ∧ q ^ a ≤ 2 * m - 1 := by
  intro h n h0 M lo no m
  cases h with
  | zero => omega
  | succ l =>
    choose e he using one_exponent M
    have size (b : Bool) : e b ≤ 2 * m := by
      have heq : 2 ^ l = 2 * m := by
        cases l with
        | zero => omega
        | succ r => exact pow_succ' 2 r
      exact (he b).2.trans heq.le
    have small (b : Bool) (u : ℕ) (odd : Odd u) (dvd : u ∣ e b) : u ≤ 2 * m - 1 := by
      have le := (Nat.le_of_dvd (he b).1.1 dvd).trans (size b)
      obtain ⟨i, hi⟩ := odd
      omega
    have pos := Nat.lcm_pos (he false).1.1 (he true).1.1
    refine ⟨e, fun b => ⟨(he b).1, size b, small b⟩, ⟨pos, two_kill no
      (kills_multiple (he false).1.2.1 (Nat.dvd_lcm_left _ _))
      (kills_multiple (he true).1.2.1 (Nat.dvd_lcm_right _ _)), ?_⟩, ?_⟩
    · intro d pd kill
      exact Nat.le_of_dvd pd (Nat.lcm_dvd (divides (he false).1 (one_kill no false kill))
        (divides (he true).1 (one_kill no true kill)))
    intro q a prime odd _ dvd
    rcases power_lcm prime (he false).1.1 (he true).1.1 dvd with H | H
    · exact ⟨⟨false, H⟩, small false _ odd.pow H⟩
    exact ⟨⟨true, H⟩, small true _ odd.pow H⟩

theorem cross_exponent :
  ∀ (h n : ℕ) [NeZero h] (M : Comparisons h n), HasCross M →
    ∀ d, IsSmithExponent M d → ∀ u : ℕ, Odd u → u ∣ d → u ≤ comparisonBound h := by
  intro h n _ M cross d hd u odd dvd
  obtain ⟨e, he, _, bound⟩ := comparison_torsion h n M
  exact bound cross u odd (dvd.trans (divides hd he.2.1))

theorem local_exponents_statement : LocalExponents := local_exponents

theorem cross_exponent_statement : CrossExponent := cross_exponent

end ConductorDescent
