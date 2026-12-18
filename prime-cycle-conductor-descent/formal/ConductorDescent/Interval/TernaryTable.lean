module

public import ConductorDescent.Statements.EightRows

/-!
# A finite test for ternary rows at order eight

For a row with two zeros and three ones record the numbers of equal pairs
at lags one, two and three as the units, tens and hundreds digits of a key.
The two row keys must sum to 444. Only three keys have a possible partner.
After putting a zero at the origin, the test checks all seven remaining
ternary letters. For every surviving key it also certifies the translate.
-/

public section

namespace ConductorDescent.Interval.Ternary

/-- A ternary row in additive exponent notation. -/
abbrev Word := Fin 8 → Fin 3

/-- The first row of the smaller class. -/
@[expose]
def first : Word := ![0, 1, 1, 1, 0, 2, 2, 2]

/-- The second row of the smaller class. -/
@[expose]
def second : Word := ![0, 1, 2, 1, 0, 2, 1, 2]

/-- The repeated row of the larger class. -/
@[expose]
def repeated : Word := ![0, 1, 1, 2, 0, 2, 2, 1]

/-- The adjoint of the repeated row. -/
@[expose]
def reversed : Word := ![0, 2, 1, 1, 0, 1, 2, 2]

/-- Multiplicity of one colour. -/
@[expose]
def count (W : Word) (j : Fin 3) : ℕ :=
  ∑ x : Fin 8, if W x = j then 1 else 0

/-- Equal-colour coincidences at one lag. -/
@[expose]
def same (W : Word) (t : Fin 8) : ℕ :=
  ∑ x : Fin 8, if W x = W (x + t) then 1 else 0

/-- A three-digit statistic of the row. -/
@[expose]
def key (W : Word) : ℕ := same W 1 + 10 * same W 2 + 100 * same W 3

private def other : List ℕ :=
  [25, 41, 42, 114, 121, 133, 140, 141, 202, 203, 212, 213, 223, 240, 302, 312, 322, 331, 411, 520]

/-- The first word is a translate of the second. -/
@[expose]
def Translate (W V : Word) : Prop := ∃ t, ∀ x, W x = V (x + t)

private def Classified (W : Word) : Prop :=
  count W 0 = 2 → count W 1 = 3 →
  key W ∈ other ∨
    (key W = 24 ∧ Translate W first) ∨
    (key W = 420 ∧ Translate W second) ∨
    (key W = 222 ∧ (Translate W repeated ∨ Translate W reversed))

private theorem table : ∀ b c d e f g h : Fin 3, Classified ![0, b, c, d, e, f, g, h] := by
  unfold Classified Translate
  decide +kernel

private theorem no_partner :
    ∀ x ∈ other, ∀ y ∈ 24 :: 420 :: 222 :: other, x + y ≠ 444 := by
  decide

private theorem shifted {W V : Word} {i : Fin 8} (h : Translate (fun j => W (j + i)) V) :
    Translate W V := by
  obtain ⟨t, h⟩ := h
  refine ⟨t - i, fun x => ?_⟩
  have eq := h (x - i)
  dsimp only at eq
  rw [sub_add_cancel, sub_add_eq_add_sub, add_sub_assoc] at eq
  exact eq

private theorem classify (W : Word) : Classified W := by
  intro zeros ones
  obtain ⟨i, hi⟩ : ∃ i, W i = 0 := by
    by_contra! none
    simp [count, none] at zeros
  let V := fun x => W (x + i)
  have hv : V = ![0, V 1, V 2, V 3, V 4, V 5, V 6, V 7] := by
    funext x
    fin_cases x
    · exact (congrArg W (zero_add i)).trans hi
    all_goals rfl
  have c (j : Fin 3) : count V j = count W j :=
    Equiv.sum_comp (Equiv.addRight i) (fun x => if W x = j then 1 else 0)
  have s (t : Fin 8) : same V t = same W t := by
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight i)
      (fun x => if W x = W (x + t) then 1 else 0))
    refine Finset.sum_congr rfl (fun x _ => ?_)
    change (if W (x + i) = W (x + t + i) then 1 else 0) =
      (if W (x + i) = W (x + i + t) then 1 else 0)
    rw [add_right_comm x t i]
  have row : Classified V := by rw [hv]; exact table _ _ _ _ _ _ _
  have result := row ((c 0).trans zeros) ((c 1).trans ones)
  rw [show key V = key W by simp only [key, s]] at result
  rcases result with fail | ⟨a, r⟩ | ⟨b, r⟩ | ⟨c, l | r⟩
  · exact Or.inl fail
  · exact Or.inr (Or.inl ⟨a, shifted r⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨b, shifted r⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨c, Or.inl (shifted l)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨c, Or.inr (shifted r)⟩))

private theorem compatible (W V : Word) (w₀ : count W 0 = 2) (w₁ : count W 1 = 3)
    (v₀ : count V 0 = 2) (v₁ : count V 1 = 3) (total : key W + key V = 444) :
    (key W = 24 ∧ Translate W first) ∨
    (key W = 420 ∧ Translate W second) ∨
    (key W = 222 ∧ (Translate W repeated ∨ Translate W reversed)) := by
  apply (classify W w₀ w₁).resolve_left
  intro h
  have hit : key V ∈ 24 :: 420 :: 222 :: other := by
    simp only [List.mem_cons]
    rcases classify V v₀ v₁ with fail | ⟨a, _⟩ | ⟨b, _⟩ | ⟨c, _⟩
    · exact Or.inr (Or.inr (Or.inr fail))
    · exact Or.inl a
    · exact Or.inr (Or.inl b)
    · exact Or.inr (Or.inr (Or.inl c))
  exact no_partner _ h _ hit total

/-- The only candidate shapes, before using any nonreal part of a lag equation. -/
theorem shapes (W V : Word) (w₀ : count W 0 = 2) (w₁ : count W 1 = 3)
    (v₀ : count V 0 = 2) (v₁ : count V 1 = 3) (total : key W + key V = 444) :
    (Translate W first ∧ Translate V second) ∨
    (Translate W second ∧ Translate V first) ∨
    ((Translate W repeated ∨ Translate W reversed) ∧
      (Translate V repeated ∨ Translate V reversed)) := by
  have left := compatible W V w₀ w₁ v₀ v₁ total
  have right := compatible V W v₀ v₁ w₀ w₁ ((Nat.add_comm _ _).trans total)
  rcases left with ⟨a, h⟩ | ⟨a, h⟩ | ⟨a, h⟩ <;>
    rcases right with ⟨b, g⟩ | ⟨b, g⟩ | ⟨b, g⟩ <;> rw [a, b] at total
  · exact absurd total (by decide)
  · exact Or.inl ⟨h, g⟩
  · exact absurd total (by decide)
  · exact Or.inr (Or.inl ⟨h, g⟩)
  · exact absurd total (by decide)
  · exact absurd total (by decide)
  · exact absurd total (by decide)
  · exact absurd total (by decide)
  · exact Or.inr (Or.inr ⟨h, g⟩)

end ConductorDescent.Interval.Ternary
