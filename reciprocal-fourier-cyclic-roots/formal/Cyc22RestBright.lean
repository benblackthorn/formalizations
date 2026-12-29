module

public import Cyc22RestCubicExclusive

/-! The two ordered parity sets retain both shared sites. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Seed

attribute [local instance] primeFact

/-- Reflection of the three pole offsets about zero. -/
@[expose] def anti : Keys := pole.image (fun t => -t)

/-- Pole set enlarged by the two distinguished residues. -/
@[expose] def bright (a b : F) : Keys := insert a (insert b pole)

/-- Reflected pole set enlarged by the same two residues. -/
@[expose] def shadow (a b : F) : Keys := insert a (insert b anti)

/-- Union of the bright and shadow residue sets. -/
@[expose] def stars (a b : F) : Keys := bright a b ∪ shadow a b

/-- Distinct additional residues outside both pole sets. -/
structure Good (a b : F) : Prop where
  apart : a ≠ b
  first : a ∉ pole ∪ anti
  second : b ∉ pole ∪ anti

theorem anti_iff (t : F) : t ∈ anti ↔ -t ∈ pole := by
  constructor
  · intro h
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
    change -x = t at he
    rwa [← he, neg_neg]
  · exact fun h => Finset.mem_image.mpr ⟨-t, h, neg_neg t⟩

theorem neg_label {k l : F} : copy k (-l) pole = copy k l anti := by
  ext x
  constructor
  · intro h
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨-t, (anti_iff _).mpr (by rwa [neg_neg]), by ring⟩
  · intro h
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨-t, (anti_iff t).mp ht, by ring⟩

theorem Good.six {a b : F} (h : Good a b) : (insert (-1) (bright a b)).card = 6 := by
  have ha : a ∉ pole ∧ a ∉ anti := by simpa only [Finset.mem_union, not_or] using h.first
  have hb : b ∉ pole ∧ b ∉ anti := by simpa only [Finset.mem_union, not_or] using h.second
  have he : (-1:F) ∈ anti := by decide
  have e₁ : (-1:F) ≠ a := fun e => ha.2 (e ▸ he)
  have e₂ : (-1:F) ≠ b := fun e => hb.2 (e ▸ he)
  have hx : (-1:F) ∉ bright a b := by
    simp [bright, e₁, e₂, show (-1:F) ∉ pole by decide]
  have hx₂ : a ∉ insert b pole := by simp [h.apart, ha.1]
  rw [Finset.card_insert_of_notMem hx, bright, Finset.card_insert_of_notMem hx₂,
    Finset.card_insert_of_notMem hb.1, show pole.card = 3 by decide]

theorem Good.eight {a b : F} (h : Good a b) : (stars a b).card = 8 := by
  have he : stars a b = insert a (insert b (pole ∪ anti)) := by
    ext x
    simp only [stars, bright, shadow, Finset.mem_insert, Finset.mem_union]
    by_cases hxa : x = a <;> by_cases hxb : x = b <;> simp [hxa, hxb]
  have hn : a ∉ insert b (pole ∪ anti) := by simp [h.apart, h.first]
  rw [he, Finset.card_insert_of_notMem hn,
    Finset.card_insert_of_notMem h.second, show (pole ∪ anti).card = 6 by decide]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top
