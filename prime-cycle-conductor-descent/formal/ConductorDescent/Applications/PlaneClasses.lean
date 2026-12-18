module

public import ConductorDescent.Applications.SharpData

/-!
# The four positive labels

Sum the two lists of counts on zero, on positions 1 through 12,
and on their negatives. Each occupied signed class has two slots.
The positive representatives therefore form a set of size four.
-/

public section

namespace ConductorDescent.SharpData

/-- Positive representatives of the nonzero residues up to sign. -/
@[expose]
def half : Finset (Fin 25) := Finset.univ.filter fun d => 1 ≤ d.val ∧ d.val < 13

/-- Positive representatives of the occupied classes. -/
@[expose]
def classes (u v : Fin 5 → Fin 25) : Finset (Fin 25) :=
  half.filter fun d => d ∈ support u ∪ support v ∨ -d ∈ support u ∪ support v

variable {u v : Fin 5 → Fin 25}

theorem count_pos {d : Fin 25} : 0 < count u d ↔ d ∈ support u := by
  simp only [count, Finset.card_pos, Finset.Nonempty, Finset.mem_filter,
    support, Finset.mem_image]

theorem counts_total (u : Fin 5 → Fin 25) : ∑ i, count u i = 5 := by
  unfold count
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp

theorem class_count (hp : Pattern u v) {d : Fin 25} (hd : d ∈ classes u v) :
    signedCount u v d = 2 := by
  obtain ⟨hx, hy⟩ := Finset.mem_filter.mp hd
  have hn : d ≠ 0 := by
    have := (Finset.mem_filter.mp hx).2
    rintro rfl
    simp at this
  rcases hy with h | h
  · exact hp.2.2.2.1 _ h hn
  have he := hp.2.2.2.1 _ h (neg_ne_zero.mpr hn)
  rw [signedCount, neg_neg, add_comm] at he
  exact he

private theorem by_class (hp : Pattern u v) {d : Fin 25} (hd : d ∈ half) :
    signedCount u v d = if d ∈ classes u v then 2 else 0 := by
  split
  · next h => exact class_count hp h
  next h =>
    simp only [classes, Finset.mem_filter, hd, true_and, Finset.mem_union, ← count_pos] at h
    unfold signedCount
    omega

theorem classes_size (hp : Pattern u v) : (classes u v).card = 4 := by
  have hs : ∑ i ∈ half, signedCount u v i = (classes u v).card * 2 := by
    rw [Finset.sum_congr rfl (fun i hi => by_class hp hi), ← Finset.sum_filter]
    have he : half.filter (fun i => i ∈ classes u v) = classes u v :=
      Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr
        (Finset.filter_subset _ _))
    rw [he, Finset.sum_const, smul_eq_mul]
  have ht : ∑ i, (count u i + count v i) = 10 := by
    rw [Finset.sum_add_distrib, counts_total, counts_total]
  have ha : Finset.univ = insert 0 (half ∪ half.image Neg.neg) := by decide
  have hb : (0 : Fin 25) ∉ half ∪ half.image Neg.neg := by decide
  have hc : Disjoint half (half.image Neg.neg) := by decide
  rw [ha, Finset.sum_insert hb, hp.1, hp.2.1, Finset.sum_union hc,
    Finset.sum_image neg_injective.injOn, ← Finset.sum_add_distrib] at ht
  change 1 + 1 + (∑ i ∈ half, signedCount u v i) = 10 at ht
  omega

end ConductorDescent.SharpData
