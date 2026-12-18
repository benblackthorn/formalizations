module

public import ConductorDescent.Applications.NativeRows
public import ConductorDescent.Applications.NativeTests
public import ConductorDescent.Statements.CyclicPairs

/-!
# Reading the native exponent words

Conversion from the original multiplicative indexing uses a
time reversal only in the second row. In both rows read the
opposite digit bin to change the convention for differences.
-/

public section

namespace ConductorDescent.Nineteen

/-- Read the same digits on the additive time group. -/
def word (e : CyclicTime 19 → Fin 5) : Word := fun i => e (Multiplicative.ofAdd i)

private theorem content (e : CyclicTime 19 → Fin 5)
    (h : ∀ d, digitCount e d + (if d = 0 then 1 else 0) = 4) : Flat (word e) := by
  intro d
  rw [sites, Finset.card_filter]
  have he := h d
  unfold digitCount at he
  rw [Finset.card_filter, ← Multiplicative.ofAdd.sum_comp] at he
  exact he

private theorem reversed (u : Word) (h : Flat u) : Flat (fun i => u (-i)) := by
  intro d
  have hd := h d
  rw [sites, Finset.card_filter, ← Equiv.sum_comp (Equiv.neg _)] at hd
  rw [sites, Finset.card_filter]
  exact hd

private theorem forward (e : CyclicTime 19 → Fin 5) (t : ZMod 19) (d : ZMod 5) :
    hist (word e) t d =
      digitCount (differenceWord e (Multiplicative.ofAdd t)) (-d) := by
  unfold digitCount
  rw [hist, Finset.card_filter, ← Multiplicative.ofAdd.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : word e i - word e (i+t) = -d ↔ word e (i+t) - word e i = d := by
    rw [← neg_sub, neg_inj]
  change (if word e (i+t) - word e i = d then 1 else 0 : ℕ) =
    if word e i - word e (i+t) = -d then 1 else 0
  simp only [he]

theorem from_flat {e f : CyclicTime 19 → Fin 5} (h : FlatCounts e f 4) :
    ∃ u v, Flat u ∧ Flat v ∧ Paired u v := by
  refine ⟨word e, fun i => word f (-i), content e h.1, reversed _ (content f h.2.1), ?_⟩
  intro t ht d
  have he : hist (fun i => word f (-i)) (-t) d = hist (word f) t d := by
    rw [hist, hist, ← Equiv.sum_comp (Equiv.neg (ZMod 19))
      (fun i => if word f (i + t) - word f i = d then 1 else 0)]
    simp only [neg_add, neg_neg]
    rfl
  rw [he, forward, forward]
  have hn : Multiplicative.ofAdd t ≠ 1 := by simpa using ht
  have he' := h.2.2 _ hn (-d)
  change _ + (if (-d : ZMod 5) = 0 then 2 else 0) = 8 at he'
  simp only [neg_eq_zero] at he'
  exact he'

end ConductorDescent.Nineteen
