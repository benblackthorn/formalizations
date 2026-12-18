module

public import ConductorDescent.Applications.ParitySlots
import ConductorDescent.Applications.PowerLabels

/-!
# Two single slots in the same signed class

Their five individual signs match up to a common sign. The
relation may couple two rows or two orientations within one row.
-/

public section

namespace ConductorDescent

namespace Slot

variable {A B : CyclicTime 24 → ℂ} {q r : Slot} {u z : ℂ}

private theorem product_pair {f : Slot → ℕ} {g : Slot → ℤ}
    (hall : ∑ x, f x = 2) (hzero : ∀ x, f x = 0 → g x = 1)
    (hne : q ≠ r) (hq : f q = 1) (hr : f r = 1) :
    ∏ x, g x = g q * g r := by
  have hsub := Finset.subset_univ ({q, r} : Finset Slot)
  rw [← Finset.prod_pair hne]
  symm
  refine Finset.prod_subset hsub (fun x hx h => hzero _ ?_)
  by_contra ha
  have hl := Finset.sum_lt_sum_of_subset hsub hx h (Nat.pos_of_ne_zero ha)
    (fun j _ _ => Nat.zero_le (f j))
  rw [hall, Finset.sum_pair hne, hq, hr] at hl
  omega

private theorem coupled_pair (hs : SharpPair A B)
    (hp : (A, B) ∈ normalizedPairs 125 (CyclicTime 24))
    (hu : u ≠ 1) (hm : u ∈ labels A ∪ labels B) (hne : q ≠ r)
    (hq : q.Single A B u) (hr : r.Single A B u) (hz : z ^ 5 = u) :
    parityProduct A z * parityProduct A z⁻¹ * (parityProduct B z * parityProduct B z⁻¹) =
      q.sign A B z * r.sign A B z := by
  have htotal : ∑ s : Slot, occurrences (s.word A B) (s.turn z) = 2 := by
    have he := hs.two_colors hp (hz.symm ▸ hm : z ^ 5 ∈ labels A ∪ labels B) (hz ▸ hu)
    unfold pairCount at he
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, word, turn, ite_true,
      Bool.false_eq_true, ite_false]
    omega
  have hprod := product_pair (g := fun x => x.sign A B z) htotal
    (fun _ h => parity_product_empty h) hne
    (hq.count (row_shape hs hp _) hu hz) (hr.count (row_shape hs hp _) hu hz)
  rw [Fintype.prod_prod_type, Fintype.prod_bool, Fintype.prod_bool,
    Fintype.prod_bool] at hprod
  exact hprod

theorem Single.sign_unit (hq : q.Single A B u) (hw : ColorShape (q.word A B))
    (hu : u ≠ 1) (hz : z ^ 5 = u) : q.sign A B z * q.sign A B z = 1 := by
  obtain ⟨he, hd⟩ := parity_single (hq.count hw hu hz)
  unfold sign
  rw [← he]
  rcases hd with h | h <;> rw [h] <;> norm_num

theorem twin_signs (hs : SharpPair A B) (hp : (A, B) ∈ normalizedPairs 125 (CyclicTime 24))
    (hu : u ≠ 1) (hm : u ∈ labels A ∪ labels B)
    (hq : q.Single A B u) (hr : r.Single A B u) :
    q.bias A B u = r.bias A B u ∨ q.bias A B u = -r.bias A B u := by
  by_cases h : q = r
  · exact Or.inl (by rw [h])
  have ht := split_of_normalized (r := 5) (n := 2) (by simp [CyclicTime]) hp
  have hq' := row_shape hs hp q
  have hr' := row_shape hs hp r
  obtain ⟨S, hS, w, hw⟩ := hq.color_set hq' hu
  have hu' : u ≠ 0 := by
    have ht' := powers_of_labels (m := 25) hp.1.1 hp.1.2.1 _ hm
    rintro rfl
    simp at ht'
  have hn (z : ℂ) (hz : z ∈ S) : z ≠ 0 := fun he =>
    hu' (by rw [← (hS z).mp hz, he, zero_pow (by decide : 5 ≠ 0)])
  let a := q.sign A B w * r.sign A B w
  have ha : a = 1 ∨ a = -1 := by
    have h₁ := parity_single (hq.count hq' hu ((hS _).mp hw))
    have h₂ := parity_single (hr.count hr' hu ((hS _).mp hw))
    unfold a sign
    rw [← h₁.1, ← h₂.1]
    rcases h₁.2 with h | h <;> rcases h₂.2 with k | k <;> rw [h, k] <;> norm_num
  have he : q.bias A B u = a * r.bias A B u := by
    rw [← hq.sum hq' hu hS, ← hr.sum hr' hu hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hw' := (hS _).mp hw
    have hz' := (hS _).mp hz
    have hc : a = q.sign A B z * r.sign A B z := by
      unfold a
      rw [← coupled_pair hs hp hu hm h hq hr hw', ← coupled_pair hs hp hu hm h hq hr hz']
      exact ht.coupled_signs (hn _ hw) (hn _ hz) (by rw [hw']; exact hu) (hw'.trans hz'.symm)
    rw [hc, mul_assoc, hr.sign_unit hr' hu hz', mul_one]
  rw [he]
  rcases ha with h | h <;> simp [h]

end Slot

end ConductorDescent
