module

public import ConductorDescent.Interval.FifteenScores

/-!
# Separating possible lifts by two lag statistics

Bit j records an allowed residue j of a score. These masks are checked
in both directions needed by the proof. First every possible partner
must set its bit. Then the complementary score of the row being tested
must set a bit for each scaling of the labels. With the small pattern
this leaves only the ternary pair. With the repeated pattern it leaves
only the ternary row or one of the eight rows in the mixed table.
-/

public section

namespace ConductorDescent.Interval.Fifteen

private def allowed (large : Bool) : ℕ :=
  if large then
    0x05afaca4391890cb0016784050cc53a4a9c2202fd7007a631ccf9f25 +
      0x0413347114112610396722098ac20022288bc889b4800ecf1e439352 * 2 ^ 224 +
      0x59af52d8220c66c96d2dc34514dd4440e94c5b418d5ad9a415467a63 * 2 ^ 448 +
      0xbedadce1cad87765a01446e840e4b7de4c2c495a2c541a48d2357419 * 2 ^ 672 +
      0x881b6d068609372888a * 2 ^ 896
  else
    0x630fb605e1c0d29451482238c976f41202090390139728131122de1b +
      0xb50a06ac8028cb752c13c1e9b434c84c06188430ba34845e8b02c913 * 2 ^ 224 +
      0x1408a1200d2c3862 * 2 ^ 448

private def recorded (large : Bool) (key : ℕ) : Prop :=
  (allowed large).testBit (key % modulus large) = true

private def available (large : Bool) (s : Fin 3) (U : Labels) : Prop :=
  ∀ m ∈ ([1, 2, 3, 4] : List (Fin 5)),
    recorded large (96 * modulus large - score large s (scale m U))

private def Plain (U : Labels) : Prop := ∀ x, U x = 0

private def Candidate (U : Labels) : Prop :=
  Plain U ∨ ∃ b j, ∀ x, U x = mixed b j x

private theorem first_scores : ∀ (a b : Fin 5) (i j : Fin 6),
    recorded false (score false 0 (fill 0 a b i j)) ∧
    (score false 0 (fill 0 a b i j) = 48 * modulus false → Plain (fill 0 a b i j)) := by
  unfold recorded Plain
  intro a
  fin_cases a <;> decide +kernel

private theorem second_scores : ∀ (a b : Fin 5) (i j : Fin 6),
    available false 1 (fill 1 a b i j) → Plain (fill 1 a b i j) := by
  unfold available recorded Plain
  intro a
  fin_cases a <;> decide +kernel

private theorem repeated_scores : ∀ (a b : Fin 5) (i j : Fin 6),
    recorded true (score true 2 (fill 2 a b i j)) ∧
    (available true 2 (fill 2 a b i j) → Candidate (fill 2 a b i j)) := by
  unfold available recorded Candidate Plain
  intro a
  fin_cases a <;> decide +kernel

private theorem plain_score : ∀ large s, score large s 0 = 48 * modulus large := by decide +kernel

private theorem nonzero_score : ∀ b j, score true 2 (mixed b j) ≠ 48 * modulus true := by
  decide +kernel

private theorem matching : ∀ b j c l,
    score true 2 (mixed b j) + score true 2 (mixed c l) = 96 * modulus true →
    c = !b ∧ l = j := by decide +kernel

private theorem first_recorded {U : Labels} (hu : Filled 0 U) :
    recorded false (score false 0 U) := by
  obtain ⟨a, b, i, j, rfl⟩ := hu
  exact (first_scores a b i j).1

private theorem repeated_recorded {U : Labels} (hu : Filled 2 U) :
    recorded true (score true 2 U) := by
  obtain ⟨a, b, i, j, rfl⟩ := hu
  exact (repeated_scores a b i j).1

private theorem repeated_candidate {U V : Labels} (hu : Filled 2 U) (hv : Filled 2 V)
    (eq : ∀ m, score true 2 (scale m U) + score true 2 (scale m V) = 96 * modulus true) :
    U = 0 ∨ ∃ b j, U = mixed b j := by
  obtain ⟨a, b, i, j, rfl⟩ := hu
  have pass : available true 2 (fill 2 a b i j) := by
    intro m _
    rw [← eq m, Nat.add_sub_cancel_left]
    exact repeated_recorded (hv.scale m)
  rcases (repeated_scores a b i j).2 pass with plain | ⟨c, l, he⟩
  · exact .inl (funext plain)
  · exact .inr ⟨c, l, funext he⟩

/-- The only lift of the first ternary representative has no fifth-root part. -/
theorem first_lifts {U V : Labels} (hu : Filled 0 U) (hv : Filled 1 V)
    (eq : ∀ m, score false 0 (scale m U) + score false 1 (scale m V) = 96 * modulus false) :
    U = 0 ∧ V = 0 := by
  have pass : available false 1 V := by
    intro m _
    rw [← eq m, Nat.add_sub_cancel]
    exact first_recorded (hu.scale m)
  obtain ⟨a, b, i, j, rfl⟩ := hv
  have plain : fill 1 a b i j = 0 := funext (second_scores a b i j pass)
  refine ⟨?_, plain⟩
  have e := eq 1
  have one (W : Labels) : scale 1 W = W := funext fun x => mul_one _
  rw [one, one, plain, plain_score] at e
  obtain ⟨c, d, l, r, rfl⟩ := hu
  exact funext ((first_scores c d l r).2 (by omega))

/-- Over the repeated pair both rows are ternary, or the two mixed words
have opposite sides and the same power index. -/
theorem repeated_lifts {U V : Labels} (hu : Filled 2 U) (hv : Filled 2 V)
    (eq : ∀ m, score true 2 (scale m U) + score true 2 (scale m V) = 96 * modulus true) :
    (U = 0 ∧ V = 0) ∨ ∃ b j, U = mixed b j ∧ V = mixed (!b) j := by
  have first := repeated_candidate hu hv eq
  have second := repeated_candidate hv hu fun m => (add_comm _ _).trans (eq m)
  have e := eq 1
  have one (W : Labels) : scale 1 W = W := funext fun x => mul_one _
  rw [one, one] at e
  rcases first with rfl | ⟨b, j, rfl⟩ <;> rcases second with rfl | ⟨c, l, rfl⟩
  · exact .inl ⟨rfl, rfl⟩
  · rw [plain_score] at e
    exact (nonzero_score c l (by omega)).elim
  · rw [plain_score] at e
    exact (nonzero_score b j (by omega)).elim
  · obtain ⟨bc, jl⟩ := matching b j c l e
    exact .inr ⟨b, j, rfl, by rw [bc, jl]⟩

end ConductorDescent.Interval.Fifteen
