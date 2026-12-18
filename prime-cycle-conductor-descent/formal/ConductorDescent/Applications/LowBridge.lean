module

public import ConductorDescent.Applications.LowRows
public import ConductorDescent.Applications.BinaryDescent
public import ConductorDescent.Statements.CyclicPairs

/-!
# Returning to the modular count test

The rows are indexed multiplicatively in the test supplied by
descent. Pull the first row back to additive indices and reverse
the additive indices of the second.
-/

public section

namespace ConductorDescent.Nineteen.Low

/-- The modular comparison after changing indices. -/
@[expose]
def Narrow : Prop := ∀ u v, Good u → Good v → Coupled u v → ¬ Wide u ∧ ¬ Wide v

private def pull (e : CyclicTime 19 → ZMod 5) : Word := fun i => e (Multiplicative.ofAdd i)

private theorem pull_good {e : CyclicTime 19 → ZMod 5} (h : ModularRow e) : Good (pull e) := by
  intro d
  have he := h d
  rw [← Multiplicative.ofAdd.sum_comp] at he
  rw [sites, Finset.card_filter, ← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero, add_comm]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp only [show (0 : ZMod 5) = d ↔ d = 0 from eq_comm] at he
  exact he

private theorem back_good {u : Word} (h : Good u) : Good (fun i => u (-i)) := by
  intro d
  have hd := h d
  rw [sites, Finset.card_filter, ← Equiv.sum_comp (Equiv.neg (ZMod 19))] at hd
  rw [sites, Finset.card_filter]
  exact hd

private theorem bin (e : CyclicTime 19 → ZMod 5) (t : ZMod 19) (d : ZMod 5) :
    (hist (pull e) t d : ZMod 5) = ∑ i, if e i - e (i * Multiplicative.ofAdd t) = -d
      then 1 else 0 := by
  rw [hist, Nat.cast_sum, ← Multiplicative.ofAdd.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have he : pull e i - pull e (i+t) = -d ↔ pull e (i+t) - pull e i = d := by
    rw [← neg_sub, neg_inj]
  change (if pull e (i+t) - pull e i = d then 1 else 0 : ZMod 5) =
    if pull e i - pull e (i+t) = -d then 1 else 0
  simp only [he]

private theorem paired {e f : CyclicTime 19 → ZMod 5} (h : ModularCounts e f) :
    Coupled (pull e) (fun i => pull f (-i)) := by
  intro t ht d
  have hb : hist (fun i => pull f (-i)) (-t) d = hist (pull f) t d := by
    rw [hist, hist, ← Equiv.sum_comp (Equiv.neg (ZMod 19))
      (fun i => if pull f (i + t) - pull f i = d then 1 else 0)]
    simp only [neg_add, neg_neg]
    rfl
  have hn : Multiplicative.ofAdd t ≠ 1 := by simpa using ht
  have he := h.2.2 _ hn (-d)
  simp only [show (0 : ZMod 5) = -d ↔ -d = 0 from eq_comm, neg_eq_zero] at he
  rw [hb, bin, bin, add_comm, ← add_assoc]
  exact he

private theorem same_image {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y)
    (f : Y → ZMod 5) : Finset.univ.image (fun i => f (e i)) = Finset.univ.image f := by
  ext d
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact (e.surjective.exists (p := fun a => f a = d)).symm

theorem binary_of_narrow (h : Narrow) : BinarySupport (CyclicTime 19) := by
  intro e f hef
  obtain ⟨ha, hb⟩ := h _ _ (pull_good hef.1) (back_good (pull_good hef.2.1)) (paired hef)
  have he : Finset.univ.image (pull e) = Finset.univ.image e :=
    same_image Multiplicative.ofAdd e
  have hf : Finset.univ.image (fun i => pull f (-i)) = Finset.univ.image f :=
    same_image ((Equiv.neg (ZMod 19)).trans Multiplicative.ofAdd) f
  unfold Wide at ha hb
  rw [he] at ha
  rw [hf] at hb
  exact ⟨Nat.le_of_not_gt ha, Nat.le_of_not_gt hb⟩

end ConductorDescent.Nineteen.Low
