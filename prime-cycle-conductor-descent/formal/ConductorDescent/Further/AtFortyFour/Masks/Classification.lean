module

public import ConductorDescent.Further.AtFortyFour.Masks.Binary
public import ConductorDescent.Further.AtFortyFour.Masks.Project

/-!
# Classification of the ternary masks

If the projected words share their zeros, a fibre of size three
would force all four fibres to vanish at a site where the projection
is nonzero. Each mask therefore leaves a whole fibre empty. In the
paired case the partner of a fibre is binary only if the test vanishes.
-/

public section

namespace ConductorDescent.FortyFour

open Finset

/-- Two disjoint nonempty binary masks, each with weight divisible by three in every fibre. -/
structure Genuine (m : Masks) : Prop where
  binary : ∀ a c, Binary (m a c)
  width : ∀ a c j, (m a c j).val + (m (!a) c j).val ≤ 1
  nonempty : ∀ a, ∃ c, m a c ≠ 0
  weight : ∀ a c, ∑ j, m a c j = 0

/-- Each fibre of each mask is empty or a translate of the fixed six-set. -/
@[expose]
def Classified (m : Masks) : Prop :=
  ∀ a c, m a c = 0 ∨ ∃ j, m a c = translate j

variable {m : Masks} {r : Route}

theorem Genuine.mirror (h : Genuine m) : Genuine (mirrored m) where
  binary a c j := h.binary a c (-j)
  width a c j := h.width a c (-j)
  nonempty a := by
    obtain ⟨c, hc⟩ := h.nonempty a
    refine ⟨c, fun e => hc ?_⟩
    funext j
    simpa only [mirrored, flip, neg_neg, Pi.zero_apply] using congrFun e (-j)
  weight a c := (Equiv.sum_comp (Equiv.neg J) (m a c)).trans (h.weight a c)

namespace Genuine

theorem facts (h : Genuine m) (a : Bool) (c : I) :
    FibreFacts (m a c) (test (m a c)) := fibre_facts (h.binary a c) (h.weight a c)

private theorem overlap (h : Genuine m) (a : Bool) (c : I) :
    size (m a c) + size (m (!a) c) ≤ 11 := by
  rw [size, size, ← sum_add_distrib]
  have bound := sum_le_card_nsmul univ (fun j => (m a c j).val + (m (!a) c j).val)
    1 (fun i _ => h.width a c i)
  simpa using bound

private theorem common (matchRows : Matches m r) (one : Single r) (a : Bool)
    (c d : I) (j : J) : test (m a c) j = 0 ↔ test (m a d) j = 0 := by
  rw [matchRows.value, matchRows.value]
  exact ⟨one _ c d, one _ d c⟩

private theorem large (h : Genuine m) (matchRows : Matches m r) (one : Single r)
    (a : Bool) (c : I) (ne : m a c ≠ 0) : 6 ≤ size (m a c) := by
  rcases ((h.facts a c).1.resolve_left ne) with big | ⟨two, j, miss⟩
  · exact big
  have all (d : I) : m a d j = 0 := by
    by_contra nz
    have same : holes (test (m a d)) = 2 := by
      rw [← two, holes, holes]
      congr 1
      exact filter_congr fun i _ => common matchRows one a d c i
    obtain ⟨t, mem, off⟩ := (h.facts a d).2.1 same j nz
    exact miss ⟨t, mem, (common matchRows one a d c _).mp off⟩
  have z : test (m a c) j = 0 := by
    rw [matchRows.value, funext all]
    exact (by decide +kernel : ∀ (s : Route) (i : I), project s (fun _ => 0) i = 0) r c
  exact (miss ⟨0, by decide, by rwa [sub_zero]⟩).elim

private theorem single_zero (h : Genuine m) (matchRows : Matches m r) (one : Single r)
    (a : Bool) (c : I) : test (m a c) = 0 := by
  obtain ⟨d, occupied⟩ := h.nonempty (!a)
  have empty : m a d = 0 := by
    by_contra ne
    have := h.overlap a d
    have := h.large matchRows one a d ne
    have := h.large matchRows one (!a) d occupied
    omega
  funext j
  apply (common matchRows one a d c j).mp
  simp [empty, test]

private theorem paired_zero (h : Genuine m) (matchRows : Matches m r) (pair : Partner r)
    (a : Bool) (c : I) : test (m a c) = 0 := by
  obtain ⟨d, eq⟩ := pair c
  apply (h.facts a c).2.2.1
  rw [show m a c + test (m a c) = m a d from funext fun j => by
    rw [Pi.add_apply, matchRows.value]
    exact eq (fun t => m a t j)]
  exact h.binary a d

private theorem classify (h : Genuine m) (o : Oriented m) : Classified m := by
  obtain ⟨r, eq, s⟩ := o
  intro a c
  apply (h.facts a c).2.2.2
  rcases s with one | pair
  · exact h.single_zero eq one a c
  exact h.paired_zero eq pair a c

theorem masks (h : Genuine m) {k : Bool} (v : Vanishing k m) :
    Classified m ∨ Classified (mirrored m) := by
  exact v.orient.imp h.classify h.mirror.classify

end Genuine

end ConductorDescent.FortyFour
