module

public import ConductorDescent.Applications.TwoIncidences
import ConductorDescent.Applications.ReflectedCounts

/-!
# Tables with at most one puncture

Negating both masks and interchanging them preserves each directed
difference count. Thus a table involving the correction can always
be arranged with its full block first.
-/

public section

namespace ConductorDescent

private theorem negate_swap (S T : Finset (ZMod 29)) (d : ZMod 29) :
    differenceCount (T.image Neg.neg) (S.image Neg.neg) d = differenceCount S T d := by
  simpa only [reflectedMask, zero_sub] using reflect_table 0 S T d

/-- A single full-by-full or full-by-punctured table. -/
@[expose]
def SlotTable (f : ZMod 29 → ℕ) : Prop :=
  ∃ S T : Finset (ZMod 29), S.card = 5 ∧ (T.card = 4 ∨ T.card = 5) ∧
    ∀ d, differenceCount S T d = f d

theorem slot_table {S T : Finset (ZMod 29)}
    (hs : S.card = 4 ∨ S.card = 5) (ht : T.card = 4 ∨ T.card = 5)
    (hp : S.card = 5 ∨ T.card = 5) : SlotTable (differenceCount S T) := by
  rcases hp with hp | hp
  · exact ⟨S, T, hp, ht, fun _ => rfl⟩
  exact ⟨_, _, (Finset.card_image_of_injective T neg_injective).trans hp,
    by rw [Finset.card_image_of_injective S neg_injective]; exact hs, negate_swap S T⟩

/-- Every nonempty family with all counts divisible by five has at least
three tables. The family is indexed, so equal tables are counted separately. -/
theorem three_tables {ι : Type*} {C : Finset ι} {f : ι → ZMod 29 → ℕ}
    (ht : ∀ i ∈ C, SlotTable (f i)) (h : ∀ d, 5 ∣ ∑ i ∈ C, f i d) :
    C.card = 0 ∨ 3 ≤ C.card := by
  classical
  by_contra! hn
  rcases (show C.card = 1 ∨ C.card = 2 by omega) with hc | hc
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc
    obtain ⟨S, T, hs, ht, he⟩ := ht i (Finset.mem_singleton_self _)
    exact one_incidence hs ht fun d => by rw [he d]; simpa using h d
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hc
  obtain ⟨S, T, hs, ht', he⟩ := ht i (by simp)
  obtain ⟨U, V, hu, hv, hf⟩ := ht j (by simp)
  exact two_incidences hs ht' hu hv fun d => by
    rw [he d, hf d]
    simpa [hij] using h d

end ConductorDescent
