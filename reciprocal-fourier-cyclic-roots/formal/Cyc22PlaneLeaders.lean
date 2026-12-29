module

public import Cyc22PlaneMultiplicity
public import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Transitive triples are indexed by their unique source and a two-subset of the outgoing keys. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- A physical source beating every other key in Y. -/
abbrev Leads (a : F) (Y : Keys) : Prop :=
  a ∈ Y ∧ ∀ b ∈ Y, b ≠ a → tone (a - b) = 1

/-- Source together with the unordered pair of its outgoing neighbours. -/
@[expose] def sources : Finset (Σ _ : F, Keys) :=
  Finset.univ.sigma fun a => (paint a (-1)).powersetCard 2

/-- Forget the choice of presentation, retaining only the three labels. -/
@[expose] def sourceSet (p : Σ _ : F, Keys) : Keys := insert p.1 p.2

/-- Unordered triples presented by a source. -/
@[expose] def transitive : Finset Keys := sources.image sourceSet

theorem source_parts {p : Σ _ : F, Keys} (hp : p ∈ sources) :
    p.2.card = 2 ∧ p.1 ∉ p.2 ∧ Leads p.1 (sourceSet p) := by
  obtain ⟨h, hc⟩ := Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp).2
  have forward (x : F) (hx : x ∈ p.2) : tone (p.1 - x) = 1 := by
    rw [opposite_key, tone_minus (color.mp (h hx)), neg_neg]
  refine ⟨hc, ?_, Finset.mem_insert_self _ _, ?_⟩
  · intro z
    exact distinct_of_sign (forward _ z) rfl
  · intro b hb ne
    exact forward b ((Finset.mem_insert.mp hb).resolve_left ne)

theorem unique_leader {a b : F} {Y : Keys} (h : Leads a Y) (k : Leads b Y) : a = b := by
  by_contra e
  have q := h.2 _ k.1 (Ne.symm e)
  have t := k.2 _ h.1 e
  rw [reversed q] at t
  omega

theorem source_injective : Set.InjOn sourceSet sources := by
  rintro ⟨a, P⟩ hp ⟨b, Q⟩ hq e
  obtain ⟨_, ha, lp⟩ := source_parts hp
  obtain ⟨_, hb, lq⟩ := source_parts hq
  rw [e] at lp
  have ab : a = b := unique_leader lp lq
  subst b
  change insert a P = insert a Q at e
  have t := congrArg (fun T : Keys => T.erase a) e
  change a ∉ P at ha
  change a ∉ Q at hb
  simp only [Finset.erase_insert ha, Finset.erase_insert hb] at t
  rw [t]

theorem transitive_card : transitive.card = 110 := by
  rw [transitive, Finset.card_image_of_injOn source_injective, sources, Finset.card_sigma]
  have h (a : F) : ((paint a (-1)).powersetCard 2).card = 10 := by
    rw [Finset.card_powersetCard, (paint_sizes a (s := 1) (Or.inl rfl)).1]; decide
  simp only [h, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
