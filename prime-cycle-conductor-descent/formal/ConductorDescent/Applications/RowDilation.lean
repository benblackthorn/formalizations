module

public import ConductorDescent.Applications.RowAngles
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Testing centered lifts on pairs of rows

Use ordinary residues for the two supports. A test is needed
only on differences within these supports. The two differences
in a comparison may come from different rows.
-/

public section

namespace ConductorDescent.Dilation

/-- All exponents of a set of labels in the generator's fundamental interval. -/
@[expose]
noncomputable def digits (q : ℕ) (ζ : ℂ) (S : Finset ℂ) : Finset ℕ :=
  (Finset.range q).filter fun i => ζ ^ i ∈ S

/-- Center a residue in the interval open at the left endpoint. -/
@[expose]
def center (q i : ℕ) : ℤ :=
  if i % q ≤ q / 2 then ↑(i % q) else ↑(i % q) - ↑q

/-- A nonzero multiplier respecting all within-row comparisons. -/
@[expose]
def RowLift (q : ℕ) (S T : Finset ℕ) : Prop :=
  ∃ d, 0 < d ∧ d < q ∧ ∀ i j k l, Within S T i j → Within S T k l →
    (q : ℤ) ∣ ((i : ℤ) - j) - ((k : ℤ) - l) →
    center q (i * d) - center q (j * d) = center q (k * d) - center q (l * d)

variable {q : ℕ} [NeZero q] {ζ : ℂ} {S T : Finset ℂ}

private theorem center_pow (hζ : IsPrimitiveRoot ζ q) (i : ℕ) :
    ζ ^ center q i = ζ ^ i := by
  rw [pow_eq_pow_mod i hζ.pow_eq_one]
  unfold center
  split
  · exact zpow_natCast _ _
  rw [zpow_sub₀ (hζ.ne_zero (NeZero.ne q)), zpow_natCast, zpow_natCast,
    hζ.pow_eq_one, div_one]

private theorem digit (hζ : IsPrimitiveRoot ζ q) (hS : ∀ x ∈ S, x ^ q = 1) (x : ℂ) :
    ∃ i < q, (x = 1 → i = 0) ∧ (x ∈ S → ζ ^ i = x) := by
  by_cases h : x = 1
  · exact ⟨0, NeZero.pos q, fun _ => rfl, fun _ => by rw [h, pow_zero]⟩
  by_cases hm : x ∈ S
  · obtain ⟨i, hi, he⟩ := hζ.eq_pow_of_pow_eq_one (hS x hm)
    exact ⟨i, hi, fun e => (h e).elim, fun _ => he⟩
  exact ⟨0, NeZero.pos q, fun _ => rfl, fun e => (hm e).elim⟩

theorem on_rows_at (hζ : IsPrimitiveRoot ζ q) (hS : ∀ x ∈ S ∪ T, x ^ q = 1) {d : ℕ}
    (hf : ∀ i j k l, Within (digits q ζ S) (digits q ζ T) i j →
      Within (digits q ζ S) (digits q ζ T) k l →
      (q : ℤ) ∣ ((i : ℤ) - j) - ((k : ℤ) - l) →
      center q (i * d) - center q (j * d) = center q (k * d) - center q (l * d)) :
    ∃ h : ℂ → ℝ, RowAngles S T d h ∧
      ∀ x ∈ S ∪ T, ∃ i < q, ζ ^ i = x ∧ h x = (center q (i * d) : ℝ) * ζ.arg := by
  choose a ha hu he using digit hζ hS
  have pair {x y : ℂ} (h : Within S T x y) :
      Within (digits q ζ S) (digits q ζ T) (a x) (a y) := by
    have hx := he x h.mem.1
    have hy := he y h.mem.2
    simpa only [Within, digits, Finset.mem_filter, Finset.mem_range, ha, true_and, hx, hy]
      using! h
  refine ⟨fun x => (center q (a x * d) : ℝ) * ζ.arg, ⟨?_, ?_, ?_⟩,
    fun x hx => ⟨a x, ha x, he x hx, rfl⟩⟩
  · simp [hu _ rfl, center]
  · intro x hx _
    rw [← turn_zpow, turn_arg (Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one
      (NeZero.ne q)), center_pow hζ, pow_mul, he _ hx]
  intro x y z w h₁ h₂ _ _ _ _ h
  have hne := hζ.ne_zero (NeZero.ne q)
  have hb : (q : ℤ) ∣ ((a x : ℤ) - a y) - ((a z : ℤ) - a w) := by
    apply (hζ.zpow_eq_one_iff_dvd _).mp
    rw [zpow_sub₀ hne, div_eq_one_iff_eq (zpow_ne_zero _ hne), zpow_sub₀ hne,
      zpow_sub₀ hne, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast,
      he _ h₁.mem.1, he _ h₁.mem.2, he _ h₂.mem.1, he _ h₂.mem.2, h]
  rw [← sub_mul, ← sub_mul, ← Int.cast_sub, ← Int.cast_sub, hf _ _ _ _ (pair h₁) (pair h₂) hb]

theorem on_rows_centered (hζ : IsPrimitiveRoot ζ q) (hS : ∀ x ∈ S ∪ T, x ^ q = 1)
    (hf : RowLift q (digits q ζ S) (digits q ζ T)) :
    ∃ d, 0 < d ∧ d < q ∧ ∃ h : ℂ → ℝ, RowAngles S T d h ∧
      ∀ x ∈ S ∪ T, ∃ i < q, ζ ^ i = x ∧ h x = (center q (i * d) : ℝ) * ζ.arg := by
  obtain ⟨d, hd, hl, he⟩ := hf
  exact ⟨d, hd, hl, on_rows_at hζ hS he⟩

theorem on_rows (hζ : IsPrimitiveRoot ζ q) (hS : ∀ x ∈ S ∪ T, x ^ q = 1)
    (hf : RowLift q (digits q ζ S) (digits q ζ T)) :
    ∃ d, 0 < d ∧ d < q ∧ ∃ h : ℂ → ℝ, RowAngles S T d h := by
  obtain ⟨d, hd, hl, h, ha, _⟩ := on_rows_centered hζ hS hf
  exact ⟨d, hd, hl, h, ha⟩

end ConductorDescent.Dilation
