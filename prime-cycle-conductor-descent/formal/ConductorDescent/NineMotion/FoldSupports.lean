module

public import ConductorDescent.NineMotion.FoldLayout

/-!
# Selecting the two lists of offsets

Choose at most two radii in increasing order, using zero
for each unused entry. The residue conditions modulo four
and the primitive condition can be tested after translation.
-/

public section

namespace ConductorDescent.NineMotion.Fold

open Motion HeightFactors Finset

variable {L M : List ℕ} {U V : Heights} {a b : ℤ} {w r s : ℕ} {D : Finset ℤ}

/-- The two address entries cover every shorter distance to an end. -/
structure Address (D : Finset ℤ) (w r s : ℕ) : Prop where
  first : r ≤ s
  second : s < (w + 1) / 2
  span : ∀ t ∈ radii D w, t = (r : ℤ) ∨ t = (s : ℤ)

theorem address (hw : 0 < w) (he : (w : ℤ) ∈ D) (hc : D.card ≤ 6) :
    ∃ r s, Address D w r s := by
  have hh := two_radii he hc
  have hl (t) (ht : t ∈ radii D w) : 0 < t ∧ 2 * t < w :=
    ⟨(mem_filter.mp ht).2.1, (mem_filter.mp ht).2.2.1⟩
  rcases (show (radii D w).card = 0 ∨ (radii D w).card = 1 ∨
      (radii D w).card = 2 by omega) with h | h | h
  · exact ⟨0, 0, le_rfl, by omega, by simp [card_eq_zero.mp h]⟩
  · obtain ⟨i, hi⟩ := card_eq_one.mp h
    have := hl i (by rw [hi]; simp)
    refine ⟨0, i.toNat, by omega, by omega, ?_⟩
    intro t ht
    rw [hi, mem_singleton] at ht
    omega
  obtain ⟨i, j, _, hij⟩ := card_eq_two.mp h
  have := hl i (by rw [hij]; simp)
  have := hl j (by rw [hij]; simp)
  refine ⟨min i.toNat j.toNat, max i.toNat j.toNat, by omega, by omega, ?_⟩
  intro t ht
  rw [hij, mem_insert, mem_singleton] at ht
  omega

private theorem within (hr : Address D w r s) (hu : Band U a w)
    (hd : distances (levels U) ⊆ D) {i : ℕ} (hi : a + i ∈ levels U) :
    i ∈ pool w r s := by
  obtain ⟨j, hj⟩ := member.mp hi
  have hl := hu.limits j
  rw [pool, List.mem_dedup, List.mem_append]
  by_cases he : i = 0 ∨ i = w
  · left
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  have hm : a + i ∈ inner U a w := mem_filter.mpr ⟨hi, by omega⟩
  rcases cover hu hd hm with h | h | h
  · right
    rw [ite_eq_left (by omega : w % 2 = 0), List.mem_singleton]
    omega
  · have := hr.span _ h
    left
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  have := hr.span _ h
  left
  simp only [List.mem_cons, List.not_mem_nil]
  omega

theorem Layout.split (h : Layout L U a) (hs : ¬Unsplit 4 U) : hasSplit L = true := by
  unfold Unsplit at hs
  push Not at hs
  obtain ⟨i, j, he, hn⟩ := hs
  obtain ⟨x, hx, hi⟩ := h.locate (member.mpr ⟨i, rfl⟩)
  obtain ⟨y, hy, hj⟩ := h.locate (member.mpr ⟨j, rfl⟩)
  exact List.any_eq_true.mpr ⟨x, hx, List.any_eq_true.mpr ⟨y, hy, by
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]; omega⟩⟩

theorem Layout.full_of (h : Layout L U a) (hf : Refinement.Full U) : full L = true := by
  refine List.all_eq_true.mpr fun i hi => ?_
  have := List.mem_range.mp hi
  obtain ⟨j, hj⟩ := hf ⟨((a + i) % 4).toNat, by omega⟩
  change U j % 4 = (((a + i) % 4).toNat : ℤ) at hj
  obtain ⟨x, hx, he⟩ := h.locate (member.mpr ⟨j, rfl⟩)
  exact List.any_eq_true.mpr ⟨x, hx, beq_iff_eq.mpr (by omega)⟩

theorem select (hr : Address D w r s) (hu : Band U a w)
    (hd : distances (levels U) ⊆ D) (hs : ¬Unsplit 4 U)
    (hi : ∃ i, a < U i ∧ U i < a + w) :
    ∃ L ∈ supports w r s, Layout L U a := by
  let L := (pool w r s).filter fun i : ℕ => decide (a + i ∈ levels U)
  have h : Layout L U a := by
    refine ⟨(List.nodup_dedup _).filter _, ?_, fun i => (hu.limits i).1⟩
    intro i
    rw [List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun he => ⟨within hr hu hd he, he⟩⟩
  have h₀ := (h.at_level 0).mpr (by simpa using (member.mpr hu.low))
  have hw := (h.at_level w).mpr (member.mpr hu.high)
  obtain ⟨i, hl, hh⟩ := hi
  have h₃ : 3 ≤ L.length := by
    rw [h.length]
    have he : ({a, U i, a + w} : Finset ℤ) ⊆ levels U :=
      insert_subset (member.mpr hu.low) (insert_subset (member.mpr ⟨_, rfl⟩)
        (singleton_subset_iff.mpr (member.mpr hu.high)))
    have := card_le_card he
    rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega),
      card_insert_of_notMem (by rw [mem_singleton]; omega), card_singleton] at this
    exact this
  refine ⟨L, List.mem_filter.mpr ⟨List.mem_sublists.mpr List.filter_sublist, ?_⟩, h⟩
  simp only [Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq]
  exact ⟨⟨⟨h₀, hw⟩, h₃⟩, h.split hs⟩

private theorem all_divide (h : Layout L U a) (hz : ∃ i, U i = 0)
    {d : ℕ} (he : ∀ j ∈ L, j % d = 0) : ∀ i, (d : ℤ) ∣ U i := by
  obtain ⟨x, hx, h₀⟩ := h.locate (member.mpr hz)
  intro i
  obtain ⟨y, hy, hi⟩ := h.locate (member.mpr ⟨i, rfl⟩)
  have hd (z) (hz : z ∈ L) : (d : ℤ) ∣ z :=
    Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero (he z hz))
  rw [show U i = (y : ℤ) - x by omega]
  exact dvd_sub (hd _ hy) (hd _ hx)

theorem not_scaled (h : Layout L U a) (k : Layout M V b)
    (hz : (∃ i, U i = 0) ∧ (∃ i, V i = 0))
    (hp : MinimalMotion.Primitive U V) (hw : 4 ≤ w) : scaled w L M ≠ true := by
  intro hs
  simp only [scaled, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_append] at hs
  exact hp (w / 3) (by omega)
    (all_divide h hz.1 (fun j hj => hs.2 j (Or.inl hj)))
    (all_divide k hz.2 (fun j hj => hs.2 j (Or.inr hj)))

end ConductorDescent.NineMotion.Fold
