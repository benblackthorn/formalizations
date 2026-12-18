module

public import Mathlib.Data.Finset.Card

/-!
# Windows in a finite comparison

The row codes are natural numbers. An admissible match has
opposite keys, the same window coordinate, and at least one
active row. Join consecutive windows by adding their sizes
and concatenating the reports.
-/

public section

namespace ConductorDescent.Pentagon.Scan

/-- A candidate predicate, two versions of its key and a common coordinate. -/
structure Test where
  /-- The condition for including a row code in the comparison. -/
  admits : ℕ → Prop
  /-- The key that must equal the right key of a matching row. -/
  left : ℕ → ℕ
  /-- The complementary key sought on the left of a matching row. -/
  right : ℕ → ℕ
  /-- The coordinate that places both members of a match in the same window. -/
  zone : ℕ → ℕ
  /-- A condition that at least one row of a match must satisfy. -/
  active : ℕ → Prop
  /-- The report entry contributed by this row when it has a match. -/
  emit : ℕ → ℕ

/-- Necessary comparisons on two row codes. -/
structure Match (T : Test) (x y : ℕ) : Prop where
  left : T.left x = T.right y
  right : T.right x = T.left y
  zone : T.zone x = T.zone y
  active : T.active x ∨ T.active y

/-- A set of distinct candidate codes. Every match in the set is reported. -/
@[expose]
def Weighted (μ : Finset ℕ → ℕ) (T : Test) (lo hi n : ℕ) (xs : List ℕ) : Prop :=
  ∃ S : Finset ℕ, μ S = n ∧
    (∀ x ∈ S, T.admits x ∧ lo ≤ T.zone x ∧ T.zone x < hi) ∧
    ∀ x ∈ S, ∀ y ∈ S, Match T x y → T.emit x ∈ xs

variable {T : Test} {lo mid hi n m : ℕ} {xs ys : List ℕ}

theorem Weighted.combine {μ : Finset ℕ → ℕ}
    (add : ∀ A B, Disjoint A B → μ (A ∪ B) = μ A + μ B)
    (h : Weighted μ T lo mid n xs) (g : Weighted μ T mid hi m ys)
    (h₁ : lo ≤ mid) (h₂ : mid ≤ hi) : Weighted μ T lo hi (n+m) (xs ++ ys) := by
  obtain ⟨A, ha, hA, hX⟩ := h
  obtain ⟨B, hb, hB, hY⟩ := g
  have hn (x y) (hx : x ∈ A) (hy : y ∈ B) : T.zone x ≠ T.zone y :=
    (Nat.lt_of_lt_of_le (hA x hx).2.2 (hB y hy).2.1).ne
  have hd : Disjoint A B := Finset.disjoint_left.mpr fun _ hx hy => hn _ _ hx hy rfl
  refine ⟨A ∪ B, by rw [add A B hd, ha, hb], ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨hc, hl, hu⟩ := hA x hx
      exact ⟨hc, hl, hu.trans_le h₂⟩
    obtain ⟨hc, hl, hu⟩ := hB x hx
    exact ⟨hc, h₁.trans hl, hu⟩
  intro x hx y hy hp
  rw [List.mem_append]
  rcases Finset.mem_union.mp hx with hx | hx <;>
    rcases Finset.mem_union.mp hy with hy | hy
  · exact Or.inl (hX x hx y hy hp)
  · exact (hn _ _ hx hy hp.zone).elim
  · exact (hn _ _ hy hx hp.zone.symm).elim
  exact Or.inr (hY x hx y hy hp)

/-- The unweighted comparison uses the number of distinct codes. -/
@[expose]
def Window (T : Test) (lo hi n : ℕ) (xs : List ℕ) : Prop := Weighted Finset.card T lo hi n xs

theorem Window.join (h : Window T lo mid n xs) (g : Window T mid hi m ys)
    (h₁ : lo ≤ mid) (h₂ : mid ≤ hi) : Window T lo hi (n+m) (xs ++ ys) :=
  Weighted.combine (fun _ _ => Finset.card_union_of_disjoint) h g h₁ h₂

/-- A cardinal upper bound supplies completeness. -/
theorem Window.covers (h : Window T lo hi n xs)
    (hcard : ∃ S : Finset ℕ, S.card ≤ n ∧ ∀ x, T.admits x → x ∈ S)
    {x y : ℕ} (hx : T.admits x) (hy : T.admits y) (hp : Match T x y) : T.emit x ∈ xs := by
  obtain ⟨A, ha, hA, hX⟩ := h
  obtain ⟨B, hb, hB⟩ := hcard
  have hs : A ⊆ B := fun z hz => hB z (hA z hz).1
  have he := Finset.eq_of_subset_of_card_le hs (hb.trans ha.symm.le)
  exact hX _ (he.symm ▸ hB x hx) _ (he.symm ▸ hB y hy) hp

end ConductorDescent.Pentagon.Scan
