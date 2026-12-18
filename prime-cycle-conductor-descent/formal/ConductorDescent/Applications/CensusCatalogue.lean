module

public import ConductorDescent.Applications.CensusChecks
import Mathlib.Data.Fintype.Sigma

/-!
# An explicit family of 405,504 ordered pairs

Choose one variant for each rotation key, then take all independent
translations of its two rows. A class invariant distinguishes the
seeds, an ordered key distinguishes variants within a seed, and
each row has no nontrivial period.
-/

public section

namespace ConductorDescent.Census

/-- An index for one variant of one seed. -/
abbrev Necklace := Σ i : Fin 34, ↥(variantKeys (seed i))

/-- A necklace and two time origins. -/
abbrev Index := Necklace × ZMod 24 × ZMod 24

theorem index_card : Fintype.card Index = 405504 := by
  simp only [Index, Necklace, Fintype.card_prod, Fintype.card_sigma, Fintype.card_coe,
    key_count, ZMod.card]

private theorem realizes (c : Necklace) :
    ∃ Q : Words, Reaches (seed c.1) Q ∧ pairKey Q = c.2.val := by
  obtain ⟨j, _, he⟩ := Finset.mem_image.mp c.2.property
  exact ⟨_, reaches_variant (seed c.1) j, he⟩

/-- Choose any one variant with a prescribed ordered rotation key. -/
noncomputable def chosen (c : Necklace) : Words := (realizes c).choose

theorem chosen_reached (c : Necklace) : Reaches (seed c.1) (chosen c) :=
  (realizes c).choose_spec.1

/-- The digit pair obtained after the two independent translations. -/
@[expose]
noncomputable def catalogue (i : Index) : Words :=
  translate i.2.1 i.2.2 (chosen i.1)

theorem catalogue_reached (i : Index) :
    Reaches (seed i.1.1) (catalogue i) := (chosen_reached _).translate _ _

theorem catalogue_valid (i : Index) : Valid (catalogue i) :=
  (catalogue_reached i).valid (checked _).1

theorem catalogue_half (i : Index) : Half (catalogue i) :=
  (catalogue_reached i).half (checked _).2.1

private theorem catalogue_key (i : Index) : pairKey (catalogue i) = i.1.2.val :=
  (pairKey_translate _ _ _).trans (realizes i.1).choose_spec.2

theorem catalogue_injective : Function.Injective catalogue := by
  rintro ⟨⟨i, x⟩, u, v⟩ ⟨⟨j, y⟩, s, t⟩ he
  have hi := congrArg classKey he
  rw [(catalogue_reached _).key, (catalogue_reached _).key] at hi
  have hij : i = j := separate_seeds hi
  subst j
  have hx := congrArg pairKey he
  rw [catalogue_key, catalogue_key] at hx
  have hxy : x = y := Subtype.ext hx
  subst y
  have hv := (chosen_reached ⟨i, x⟩).valid (checked i).1
  have hu : u = s := shift_free hv.1 (congrArg Prod.fst he)
  have hv' : v = t := shift_free hv.2.1 (congrArg Prod.snd he)
  rw [hu, hv']

end ConductorDescent.Census
