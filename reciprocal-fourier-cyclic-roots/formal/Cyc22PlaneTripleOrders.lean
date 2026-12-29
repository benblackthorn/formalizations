module

public import Cyc22PlaneLeaders

/-! Ordering each source triple and excluding all leaders from a directed cycle. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

theorem transitive_view {Y : Keys} (h : Y ∈ transitive) :
    ∃ a b c : F, SourceView a b c ∧ Y = {a, b, c} := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨n, hn, l⟩ := source_parts hp
  obtain ⟨b, c, bc, z⟩ := Finset.card_eq_two.mp n
  have leads (x : F) (hx : x ∈ p.2) : tone (p.1 - x) = 1 := by
    apply l.2 x (Finset.mem_insert_of_mem hx)
    intro e
    exact hn (e ▸ hx)
  have ab := leads b (by rw [z]; simp)
  have ac := leads c (by rw [z]; simp)
  rcases tone_sign (sub_ne_zero.mpr bc) with q | q
  · exact ⟨p.1, b, c, ⟨ab, ac, q⟩, by rw [sourceSet, z]⟩
  · have cb : tone (c - b) = 1 := by rw [opposite_key, q, neg_neg]
    refine ⟨p.1, c, b, ⟨ac, ab, cb⟩, ?_⟩
    rw [sourceSet, z]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact or_congr Iff.rfl or_comm

theorem no_cycle_leader {a b c : F} (h : CycleView a b c) (x : F) :
    ¬ Leads x {a, b, c} := by
  intro hx
  obtain ⟨ab, ac, bc⟩ := cycle_sep h
  have u := hx.1
  simp only [Finset.mem_insert, Finset.mem_singleton] at u
  rcases u with u | u | u <;> subst x
  · have t := hx.2 _ (by simp : c ∈ ({a, b, c} : Keys)) ac.symm
    rw [reversed h.2.2] at t
    omega
  · have t := hx.2 _ (by simp : a ∈ ({a, b, c} : Keys)) ab
    rw [reversed h.1] at t
    omega
  · have t := hx.2 _ (by simp : b ∈ ({a, b, c} : Keys)) bc
    rw [reversed h.2.1] at t
    omega

theorem cycle_outside {a b c : F} (h : CycleView a b c) :
    ({a, b, c} : Keys) ∉ transitive := by
  intro z
  obtain ⟨p, hp, e⟩ := Finset.mem_image.mp z
  have l := (source_parts hp).2.2
  rw [e] at l
  exact no_cycle_leader h _ l

theorem size_triple {a b c : F} (h : Separated a b c) : ({a, b, c} : Keys).card = 3 := by
  have ha : a ∉ ({b, c} : Keys) := by simp [h.1, h.2.1]
  have hb : b ∉ ({c} : Keys) := by simp [h.2.2]
  rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb, Finset.card_singleton]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
