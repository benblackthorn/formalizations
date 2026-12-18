module

public import ConductorDescent.Statements.HeightData
import ConductorDescent.Boundary.Roots

/-!
# Recovering a unit step and bounding the height differences

Every within-row difference lies between minus one and one. With the marked
height zero included, two heights differ by one. At any nonidentity root
these give two actual sites, even when one of the two heights is marked.
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u

private def ShortStep (a : Fin 3 → ℤ) : Prop :=
  (∀ i j : Option (Fin 3), -1 ≤ i.elim 0 a - j.elim 0 a ∧ i.elim 0 a - j.elim 0 a ≤ 1) ∧
    ∃ i j : Option (Fin 3), i.elim 0 a - j.elim 0 a = 1

private theorem step_permutation {a : Fin 3 → ℤ} (h : ShortStep a) (σ : Equiv.Perm (Fin 3)) :
    ShortStep (a ∘ σ) := by
  obtain ⟨bound, i, j, step⟩ := h
  have back (t : Option (Fin 3)) :
      (t.map σ.symm).elim 0 (a ∘ σ) = t.elim 0 a := by
    cases t <;> simp
  refine ⟨?_, i.map σ.symm, j.map σ.symm, by rw [back, back, step]⟩
  intro k m
  have bm := bound (k.map σ) (m.map σ)
  cases k <;> cases m <;> exact bm

private theorem step_negative {a : Fin 3 → ℤ} (h : ShortStep a) : ShortStep (-a) := by
  obtain ⟨bound, i, j, step⟩ := h
  have neg (t : Option (Fin 3)) : t.elim 0 (-a) = -(t.elim 0 a) := by
    cases t <;> simp
  refine ⟨?_, j, i, by rw [neg, neg, neg_sub_neg, step]⟩
  intro k m
  rw [neg, neg, neg_sub_neg]
  exact bound m k

private theorem step_match {a x : Fin 3 → ℤ} (h : MatchesTriple a x) (s : ShortStep x) :
    ShortStep a := by
  rcases h with ⟨σ, rfl | rfl⟩
  · exact step_permutation s σ
  · exact step_negative (step_permutation s σ)

private theorem pattern_steps {a b : Fin 3 → ℤ} (h : HeightPattern a b) :
    ShortStep a ∧ ShortStep b := by
  have basic : ShortStep ![1,1,0] := by unfold ShortStep; decide
  exact ⟨step_match h.1 basic, step_match h.2 basic⟩

variable {p : ℕ} {G : Type u} {W : G → ℂ} {u : G → ℤ} {a : Fin 3 → ℤ}

/-- The extra occurrence can never carry a letter other than one. -/
theorem actual_site (h : CycleHeights p W u a) (i : Option (Fin 3))
    {z : ℂ} (hz : z ∈ roots p) (hn : z ≠ 1) :
    ∃ x, W x = z ∧ u x = i.elim 0 a := by
  obtain ⟨e, _, he⟩ := h
  have entry := he i ⟨z, hz⟩
  revert entry
  cases e (i, ⟨z, hz⟩) with
  | none => exact fun entry => False.elim (hn entry.1.symm)
  | some x => exact fun entry => ⟨x, entry⟩

/-- Each row admits two equally coloured sites at heights differing by one. -/
@[expose]
def UnitStep (W : G → ℂ) (u : G → ℤ) : Prop :=
  ∃ x y, W x = W y ∧ u x - u y = 1

private theorem unit_step (lo : 1 < p) (h : CycleHeights p W u a) (s : AdjacentHeights a) :
    UnitStep W u := by
  obtain ⟨i, j, step⟩ := s
  have hζ := root_primitive p (by omega)
  obtain ⟨x, hx, ux⟩ := actual_site h i hζ.pow_eq_one (hζ.ne_one lo)
  obtain ⟨y, hy, uy⟩ := actual_site h j hζ.pow_eq_one (hζ.ne_one lo)
  exact ⟨x, y, hx.trans hy.symm, by rw [ux, uy, step]⟩

private theorem site_index (h : CycleHeights p W u a) (x : G) :
    ∃ i : Option (Fin 3), u x = i.elim 0 a := by
  obtain ⟨e, _, he⟩ := h
  obtain ⟨⟨i, w⟩, hx⟩ := e.surjective (some x)
  have eq := (he i w).2
  rw [hx] at eq
  exact ⟨_, eq⟩

private theorem site_bound (h : CycleHeights p W u a) (s : ShortStep a) (x : G) :
    u x ∈ Set.Icc (-1) 1 := by
  obtain ⟨i, hi⟩ := site_index h x
  rw [hi]
  simpa [Set.mem_Icc] using s.1 i none

theorem site_span (h : CycleHeights p W u a) (s : MatchesTriple a ![1,1,0]) (x y : G) :
    u x - u y ∈ Set.Icc (-1) 1 := by
  obtain ⟨i, hi⟩ := site_index h x
  obtain ⟨j, hj⟩ := site_index h y
  rw [hi, hj]
  exact (step_match s (by unfold ShortStep; decide)).1 i j

variable [Group G] [Fintype G] {P : OrderedRows G} {U : SiteHeights G}

/-- A pair passing the two-level test meets the consecutive-height condition. -/
theorem consecutive (h : (P, U) ∈ successfulAssignments p G) :
    (P, U) ∈ testedAssignments p G (fun a b => AdjacentHeights a ∧ AdjacentHeights b) := by
  obtain ⟨a, b, ha, hb, ab⟩ := h.2.1
  have steps := pattern_steps ab
  exact ⟨h.1, ⟨a, b, ha, hb, steps.1.2, steps.2.2⟩, h.2.2⟩

/-- Adjacent cycle heights give a pair of actual sites on either row. -/
theorem adjacent_steps (lo : 1 < p)
    (h : (P, U) ∈ testedAssignments p G (fun a b => AdjacentHeights a ∧ AdjacentHeights b)) :
    UnitStep P.1 U.1 ∧ UnitStep P.2 U.2 := by
  obtain ⟨a, b, ha, hb, sa, sb⟩ := h.2.1
  exact ⟨unit_step lo ha sa, unit_step lo hb sb⟩

theorem assignment_steps (lo : 1 < p) (h : (P, U) ∈ successfulAssignments p G) :
    UnitStep P.1 U.1 ∧ UnitStep P.2 U.2 := adjacent_steps lo (consecutive h)

/-- Both rows of site heights take values in a fixed finite interval. -/
theorem assignment_bounds (h : (P, U) ∈ successfulAssignments p G) (x : G) :
    U.1 x ∈ Set.Icc (-1) 1 ∧ U.2 x ∈ Set.Icc (-1) 1 := by
  obtain ⟨a, b, ha, hb, ab⟩ := h.2.1
  obtain ⟨sa, sb⟩ := pattern_steps ab
  exact ⟨site_bound ha sa x, site_bound hb sb x⟩

/-- The same short interval bounds every within-row height difference. -/
theorem assignment_span (h : (P, U) ∈ successfulAssignments p G) (x y : G) :
    U.1 x - U.1 y ∈ Set.Icc (-1) 1 ∧ U.2 x - U.2 y ∈ Set.Icc (-1) 1 := by
  obtain ⟨a, b, ha, hb, ab⟩ := h.2.1
  exact ⟨site_span ha ab.1 x y, site_span hb ab.2 x y⟩

end ConductorDescent.Interval
