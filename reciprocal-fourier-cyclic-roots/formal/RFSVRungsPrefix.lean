module

public import Mathlib.RingTheory.Ideal.Maps

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Koszul

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The first n power equations together with the parameter. -/
noncomputable def initialIdeal (t : R) (h : ℕ → R) : ℕ → Ideal R
  | 0 => Ideal.span {t}
  | n + 1 => Ideal.span {h n} ⊔ initialIdeal t h n

theorem initial_zero (t : R) (h : ℕ → R) : initialIdeal t h 0 = Ideal.span {t} := by
  rw [initialIdeal]

theorem initial_succ (t : R) (h : ℕ → R) (n : ℕ) :
    initialIdeal t h (n + 1) = Ideal.span {h n} ⊔ initialIdeal t h n := by
  rw [initialIdeal]

theorem initial_contains (t : R) (h : ℕ → R) (n : ℕ) :
    t ∈ initialIdeal t h n ∧ ∀ j, j < n → h j ∈ initialIdeal t h n := by
  induction n with
  | zero =>
      rw [initial_zero]
      exact ⟨Ideal.subset_span (by rfl), fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ n ih =>
      rw [initial_succ]
      have hr : initialIdeal t h n ≤ Ideal.span {h n} ⊔ initialIdeal t h n := le_sup_right
      have hl : Ideal.span {h n} ≤ Ideal.span {h n} ⊔ initialIdeal t h n := le_sup_left
      refine ⟨hr ih.1, ?_⟩
      intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with he | hlt
      · subst j
        exact hl (Ideal.subset_span (by rfl))
      · exact hr (ih.2 j hlt)

theorem initial_le (t : R) (h : ℕ → R) (n : ℕ) (I : Ideal R)
    (ht : t ∈ I) (hh : ∀ j, j < n → h j ∈ I) : initialIdeal t h n ≤ I := by
  induction n with
  | zero =>
      rw [initial_zero]
      exact (Ideal.span_singleton_le_iff_mem _).mpr ht
  | succ n ih =>
      rw [initial_succ]
      exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (hh n n.lt_succ_self))
        (ih fun j hj => hh j (Nat.lt_trans hj (Nat.lt_succ_self n)))

theorem initial_map (f : R →+* S) (t : R) (h : ℕ → R) (n : ℕ) :
    (initialIdeal t h n).map f = initialIdeal (f t) (f ∘ h) n := by
  induction n with
  | zero => rw [initial_zero, initial_zero, Ideal.map_span, Set.image_singleton]
  | succ n ih =>
      simp only [initial_succ, Ideal.map_sup, Ideal.map_span,
        Set.image_singleton, ih, Function.comp_apply]

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Koszul
