module

public import ConductorDescent.Interval.EndpointRows

/-!
# Twenty-five directions for the lag products

In either row the four cycle phases give at most twelve nontrivial
ordered ratios of pth powers. The two rows and the two corrections
need at most twenty-five values in all.
-/

public section

namespace ConductorDescent.Interval

open Boundary

open Finset

universe u

variable {k p : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}

private theorem labels (pp : p.Prime)
    (four : FourCycles k p (rowBag (completedRow A))) :
    ∃ f : Fin 4 → ℂ, ∀ x, ∃ i, A x ^ p = f i := by
  obtain ⟨_, _, ⟨a, b, _, _, rfl⟩, ⟨c, d, _, _, rfl⟩, eq⟩ := four
  refine ⟨![a ^ p, b ^ p, c ^ p, d ^ p], fun x => ?_⟩
  have hit : A x ∈ rowBag (completedRow A) :=
    Multiset.mem_map.mpr ⟨some x, mem_univ_val _, rfl⟩
  simp only [eq, Multiset.mem_add] at hit
  rcases hit with (l | r) | u | v
  · exact ⟨0, cycle_power pp l⟩
  · exact ⟨1, cycle_power pp r⟩
  · exact ⟨2, cycle_power pp u⟩
  · exact ⟨3, cycle_power pp v⟩

/-- Ordered ratios from different cycles. -/
noncomputable def directions {n : ℕ} (f : Fin n → ℂ) : Finset ℂ :=
  (univ.filter fun t : Fin n × Fin n => t.1 ≠ t.2).image (fun t => f t.1 / f t.2)

private theorem at_most_twelve (f : Fin 4 → ℂ) : (directions f).card ≤ 12 :=
  card_image_le.trans (by decide)

omit [Fintype G] in
theorem in_directions {n : ℕ} (hk : k ≠ 0) (row : IsRow k A) {f : Fin n → ℂ}
    (labels : ∀ x, ∃ i, A x ^ p = f i) (x y : G) :
    (A x * star (A y)) ^ p = 1 ∨ (A x * star (A y)) ^ p ∈ directions f := by
  obtain ⟨i, hi⟩ := labels x
  obtain ⟨j, hj⟩ := labels y
  rw [star_eq_inv hk (row y), ← div_eq_mul_inv, div_pow, hi, hj]
  by_cases ne : i = j
  · subst i
    exact .inl (div_self (hj ▸ pow_ne_zero _ (letter_ne_zero hk (row y))))
  exact .inr (mem_image.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, ne⟩, rfl⟩)

variable [Group G]

theorem few_directions (hk : k ≠ 0) (pp : p.Prime) (ha : IsRow k A) (hb : IsRow k B)
    (l : FourCycles k p (rowBag (completedRow A)))
    (r : FourCycles k p (rowBag (completedRow B))) (t : G) :
    (powerImage p (rowBag (correctedList A B t))).card ≤ 25 := by
  obtain ⟨f, left⟩ := labels pp l
  obtain ⟨g, right⟩ := labels pp r
  let S := insert 1 (directions f ∪ directions g)
  have size : S.card ≤ 25 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_union_le _ _).trans
      (Nat.add_le_add (at_most_twelve f) (at_most_twelve g))))
  refine (card_le_card ?_).trans size
  intro z hz
  obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hz)
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hv
  simp only [S, mem_insert, mem_union]
  rcases i with (_ | x) | (_ | x)
  · exact .inl (one_pow _)
  · exact (in_directions hk ha left x (x * t)).imp id Or.inl
  · exact .inl (one_pow _)
  · exact (in_directions hk hb right x (x * t)).imp id Or.inr

end ConductorDescent.Interval
