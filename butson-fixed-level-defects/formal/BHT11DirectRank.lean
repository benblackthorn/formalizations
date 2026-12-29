module

public import BHT11DirectPack

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public section

noncomputable section
namespace BHT11Direct.Sectors
open scoped Classical
open Module

variable {q p : ℕ} {ζ η : ℂ}

/-- Units equal to either sign of one, excluded from the remaining frequency count. -/
private abbrev Omit (q : ℕ) :=
  {v : (ZMod q)ˣ // (v : ZMod q) = 1 ∨ (v : ZMod q) = -1}

/-- Label the omitted units by the two possible signs. -/
private def signs (q : ℕ) : Bool → Omit q
  | false => ⟨1,Or.inl rfl⟩
  | true => ⟨⟨-1,-1,by ring,by ring⟩,Or.inr rfl⟩

private theorem two_signs (two : (2 : ZMod q) ≠ 0) : Function.Bijective (signs q) := by
  have ne : signs q false ≠ signs q true := by
    intro h
    have e : (1 : ZMod q) = -1 := congrArg (fun x : Omit q => (x.val : ZMod q)) h
    apply two
    calc
      _ = (1 : ZMod q) + 1 := by ring
      _ = -1 + 1 := congrArg (fun t : ZMod q => t+1) e
      _ = _ := by ring
  constructor
  · intro x y h
    cases x <;> cases y
    · rfl
    · exact (ne h).elim
    · exact (ne h.symm).elim
    · rfl
  · rintro ⟨v,h|h⟩
    · refine ⟨false,?_⟩
      apply Subtype.ext
      apply same_unit
      exact h.symm
    · refine ⟨true,?_⟩
      apply Subtype.ext
      apply same_unit
      exact h.symm

variable [NeZero q] [NeZero p] [Fintype ((ZMod q)ˣ)]

omit [NeZero q] in
theorem miss_count (two : (2 : ZMod q) ≠ 0) :
    Fintype.card (Miss q) = Fintype.card ((ZMod q)ˣ) - 2 := by
  have h : Fintype.card (Omit q) = 2 :=
    (Fintype.card_congr (Equiv.ofBijective (signs q) (two_signs two))).symm.trans
      (by decide : Fintype.card Bool = 2)
  have e := Fintype.card_subtype_compl
    (fun v : (ZMod q)ˣ => (v : ZMod q) = 1 ∨ (v : ZMod q) = -1)
  rw [h] at e
  exact e

omit [NeZero q] in
theorem label_count (two : (2 : ZMod q) ≠ 0) (p r : ℕ) [NeZero p] :
    Fintype.card (Label q p r) =
      (Fintype.card ((ZMod q)ˣ))^2 * (Fintype.card ((ZMod q)ˣ) - 2) * (p^r)^2 := by
  unfold Label Word
  simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, miss_count two]
  ring

theorem sector_rank (law : RootLaw p η) (root : RootLaw q ζ)
    (faith : Function.Injective (fun v : ZMod q => phase ζ v))
    (liftNat : ∀ t : ZMod q, ∃ n : ℕ, (n : ZMod q) = t)
    (two : (2 : ZMod q) ≠ 0) (ρ : ZMod q →+* ZMod p) (r : ℕ) :
    finrank ℂ ↥(Joint ζ η ρ r) +
      (Fintype.card ((ZMod q)ˣ))^2 * (Fintype.card ((ZMod q)ˣ) - 2) * (p^r)^2 ≤
      finrank ℂ ↥(Single ζ η ρ r) := by
  let b := finBasis ℂ (↥(Joint ζ η ρ r) × (Label q p r → ℂ))
  have hi : LinearIndependent ℂ (fun i => merge law root ρ r (b i)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c h
    apply Fintype.linearIndependent_iff.mp b.linearIndependent c
    apply independent law root faith liftNat two ρ r
    rw [map_sum,map_zero]
    simpa only [map_smul] using h
  have k := hi.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_prod, finrank_pi, label_count two] at k
  exact k

/-- No dependence on the prime divisor in the constant or the starting height. -/
theorem sector_uniform (law : RootLaw p η) (root : RootLaw q ζ)
    (faith : Function.Injective (fun v : ZMod q => phase ζ v))
    (liftNat : ∀ t : ZMod q, ∃ n : ℕ, (n : ZMod q) = t)
    (two : (2 : ZMod q) ≠ 0) (v : Miss q) (ρ : ZMod q →+* ZMod p) (r : ℕ) :
    (q^2 * p^r)^2 ≤ q^4 * (finrank ℂ ↥(Single ζ η ρ r) - finrank ℂ ↥(Joint ζ η ρ r)) := by
  let : Nonempty (Miss q) := ⟨v⟩
  have m : 0 < Fintype.card (Miss q) := Fintype.card_pos
  rw [miss_count two] at m
  have n : 0 < Fintype.card ((ZMod q)ˣ) := Fintype.card_pos
  have good : 1 ≤ (Fintype.card ((ZMod q)ˣ))^2 * (Fintype.card ((ZMod q)ˣ) - 2) :=
    mul_pos (pow_pos n _) m
  have h := Nat.mul_le_mul_right ((p^r)^2) good
  rw [one_mul] at h
  have k := sector_rank law root faith liftNat two ρ r
  have low : (p^r)^2 ≤ finrank ℂ ↥(Single ζ η ρ r) - finrank ℂ ↥(Joint ζ η ρ r) := by
    have sub := Nat.sub_le_sub_right k (finrank ℂ ↥(Joint ζ η ρ r))
    rw [Nat.add_sub_cancel_left] at sub
    exact h.trans sub
  calc
    _ = q^4 * (p^r)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ low

end BHT11Direct.Sectors
