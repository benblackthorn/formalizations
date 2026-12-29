module

public import Cyc22PlaneIncidences
import Mathlib.Data.Fintype.Prod

/-! The exact factor forty-four lifts the labelled incidence count, without any quotient. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- Ordered coding map; its domain is the incidence set times the three literal flags. -/
@[expose] noncomputable def physical (p : (Keys × Keys) × Flags) : Masks :=
  (placed p.2.1 p.1.2ᶜ p.1.1, columns p.2.2.1 p.2.2.2)

theorem physical_mem (q : C22ProjectiveRoot) {Y S : Keys} (t : Flags)
    (h : (Y, S) ∈ pairs) : Member q (physical ((Y, S), t)).1 (physical ((Y, S), t)).2 := by
  obtain ⟨sy, ss, e⟩ := mem_pairs.mp h
  exact (exact_filter q _ _).mpr
    ⟨Sᶜ, Y, t.2.1, t.2.2, placement t.1 _ _, complement_six ss, sy, rfl,
      by rw [compl_compl]; exact e⟩

theorem physical_unique {Y S T R : Keys} {b d : Bool} {h k : F} {ε δ : Bool}
    (p : (Y, S) ∈ pairs) (z : (T, R) ∈ pairs)
    (e : physical ((Y, S), b, h, ε) = physical ((T, R), d, k, δ)) :
    ((Y, S), b, h, ε) = ((T, R), d, k, δ) := by
  obtain ⟨sy, ss, _⟩ := mem_pairs.mp p
  obtain ⟨_, sr, _⟩ := mem_pairs.mp z
  have left : placed b Sᶜ Y = placed d Rᶜ T := congrArg Prod.fst e
  have right : columns h ε = columns k δ := congrArg Prod.snd e
  have o := placement b Sᶜ Y
  rw [left] at o
  obtain ⟨eq, rfl⟩ := oriented_unique o (placement d _ _) sy (complement_six sr)
  have t : S = R := by
    simpa only [compl_compl] using congrArg (fun a : Keys => aᶜ) eq
  subst R
  have hd := placed_unique (complement_six ss) sy left
  obtain ⟨a, c⟩ := columns_unique right
  rw [hd, a, c]

theorem ordered_lift (q : C22ProjectiveRoot) :
    ((majorSix q).filter fun p => doubles p.2 = 0).card = pairs.card * 44 := by
  have hf : (Finset.univ : Finset Flags).card = 44 := by
    simp [Flags, Fintype.card_prod, ZMod.card]
  rw [← hf, ← Finset.card_product]
  symm
  apply Finset.card_bij (fun p _ => physical p)
  · rintro ⟨⟨Y, S⟩, t⟩ hp
    exact physical_mem q t (Finset.mem_product.mp hp).1
  · rintro ⟨⟨Y, S⟩, b, h, ε⟩ p ⟨⟨T, R⟩, d, k, δ⟩ z e
    exact physical_unique (Finset.mem_product.mp p).1 (Finset.mem_product.mp z).1 e
  · rintro ⟨U, V⟩ p
    obtain ⟨X, Y, h, ε, o, sx, sy, rfl, cop⟩ := (exact_filter q U V).mp p
    obtain ⟨b, hb⟩ := placed_exists o
    refine ⟨((Y, Xᶜ), b, h, ε), Finset.mem_product.mpr
      ⟨mem_pairs.mpr ⟨sy, complement_five sx, cop⟩, Finset.mem_univ _⟩, ?_⟩
    simp only [physical, compl_compl, hb]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
