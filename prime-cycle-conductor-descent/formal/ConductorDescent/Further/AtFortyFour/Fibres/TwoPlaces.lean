module

public import ConductorDescent.Further.AtFortyFour.Fibres.Layout

/-!
# At most two translates

In a balanced row no nonzero summand stands alone. Two distinct
translates must therefore use all four fibres between them.
-/

public section

namespace ConductorDescent.FortyFour

open Finset

variable {u : Tags} {v : I → J}

private def block (u : Tags) (v : I → J) (c : I) : Finset I :=
  univ.filter fun d => u d ≠ 0 ∧ v d = v c

private theorem two_per {i : I} (h : Balance u v i) (c : I) (hc : u c ≠ 0) :
    2 ≤ (block u v c).card := by
  have mem : c ∈ block u v c := mem_filter.mpr ⟨mem_univ _, hc, rfl⟩
  have pair : ∃ d ∈ block u v c, d ≠ c := by
    by_contra! single
    have eq : (fun d => if v d = v c then u d else 0) =
        (fun d => if d = c then u c else 0) := by
      funext d
      by_cases e : d = c
      · simp [e]
      by_cases t : v d = v c
      · have z : u d = 0 := by
          by_contra ne
          exact e (single d (mem_filter.mpr ⟨mem_univ _, ne, t⟩))
        simp [e,z]
      simp [e,t]
    have z := h c hc
    rw [eq] at z
    exact (by decide +kernel : ∀ (a b : I) (x : ZMod 3), x ≠ 0 →
      row (fun d => if d = a then x else 0) b ≠ 0) c i _ hc z
  obtain ⟨d, hd, ne⟩ := pair
  exact one_lt_card.mpr ⟨d, hd, c, mem, ne⟩

private theorem exhausted {i : I} (h : Balance u v i) (c d : I)
    (hc : u c ≠ 0) (hd : u d ≠ 0) (diff : v c ≠ v d) :
    ∀ t, v t = v c ∨ v t = v d := by
  have dis : Disjoint (block u v c) (block u v d) := by
    apply disjoint_left.mpr
    intro t tc td
    exact diff ((mem_filter.mp tc).2.2.symm.trans (mem_filter.mp td).2.2)
  have all : block u v c ∪ block u v d = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ, Fintype.card_fin, card_union_of_disjoint dis]
    exact Nat.add_le_add (two_per h c hc) (two_per h d hd)
  intro t
  have mem : t ∈ block u v c ∪ block u v d := by rw [all]; exact mem_univ _
  exact (mem_union.mp mem).imp (fun hc => (mem_filter.mp hc).2.2)
    fun hd => (mem_filter.mp hd).2.2

theorem two_places (h : Needed u v) :
    ∃ a b : J, ∀ t, u t ≠ 0 → v t = a ∨ v t = b := by
  obtain ⟨c, hc⟩ := h.1 true
  obtain ⟨i, eq, _⟩ := h.2
  by_cases same : ∀ t, u t ≠ 0 → v t = v c
  · exact ⟨v c, v c, fun t ht => Or.inl (same t ht)⟩
  push Not at same
  obtain ⟨d,hd,ne⟩ := same
  have nz : u c ≠ 0 := hc ▸ colour_ne true
  exact ⟨v c, v d, fun t _ => exhausted eq c d nz hd (Ne.symm ne) t⟩

variable {α : Type} [DecidableEq α] {z : I → α}

private theorem recode (eq : ∀ c d, u c ≠ 0 → u d ≠ 0 → (z d = z c ↔ v d = v c))
    {i : I} (balance : Balance u v i) : Balance u z i := by
  intro c hc
  have f (d : I) : (if z d = z c then u d else 0) = if v d = v c then u d else 0 := by
    by_cases hd : u d = 0
    · simp [hd]
    simp only [eq c d hc hd]
  simp_rw [f]
  exact balance c hc

theorem recode_needed (h : Needed u v)
    (eq : ∀ c d, u c ≠ 0 → u d ≠ 0 → (z d = z c ↔ v d = v c)) : Needed u z := by
  obtain ⟨both,i,bal,other⟩ := h
  refine ⟨both,i,recode eq bal,?_⟩
  rcases other with full | ⟨j, ne, sec⟩ | lone
  · exact Or.inl full
  · exact Or.inr (Or.inl ⟨j,ne,recode eq sec⟩)
  have yes (c : I) (hc : secondTag u c ≠ 0) : u c ≠ 0 := by
    intro bad
    simp +decide [secondTag, bad] at hc
  exact Or.inr (Or.inr (recode (fun c d hc hd => eq c d (yes c hc) (yes d hd)) lone))

end ConductorDescent.FortyFour
