module

public import ConductorDescent.NineMotion.Middle.Form
public import ConductorDescent.Applications.TripleCoverage

/-!
# The four- and five-element representatives

Read the two initial ranges from the checked affine catalogue.
They cover all translations and nonzero dilations.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Pairs

open OddCatalog Triples

private theorem tags :
    walk 30 seedColumn (fun _ => 1) 29 4 = 2^33 - 1 ∧
    (walk 30 seedColumn (fun _ => 1) 29 4 |||
      walk 30 seedColumn (fun _ => 1) 29 5) = 2^183 - 1 := by decide +kernel

variable {i : ℕ} {S : Mask}

theorem seed_bounds (hi : i < 12554) :
    ((seed i).card = 4 ↔ i < 33) ∧
    ((seed i).card = 4 ∨ (seed i).card = 5 ↔ i < 183) := by
  have hf := congrArg (·.testBit i) tags.1
  have hg := congrArg (·.testBit i) tags.2
  rw [Nat.testBit_or] at hg
  rw [Bool.eq_iff_iff] at hf hg
  simp only [Bool.or_eq_true,bit_size (seed_width hi) (by decide : 4 < 30),
    bit_size (seed_width hi) (by decide : 5 < 30),Nat.testBit_two_pow_sub_one,
    decide_eq_true_eq] at hf hg
  exact ⟨hf,hg⟩

/-- The size at a given catalogue index. -/
@[expose] def count (i : ℕ) := if i < 33 then 4 else 5

theorem size_seed (hi : i < 183) : (seed i).card = count i := by
  obtain ⟨ha,hb⟩ := seed_bounds (by omega : i < 12554)
  rw [count]
  split
  · exact ha.mpr (by assumption)
  exact (hb.mpr hi).resolve_left (ha.not.mpr (by assumption))

theorem cover (hs : S.card = 4 ∨ S.card = 5) :
    ∃ i < 183, ∃ a b : Site, a ≠ 0 ∧ pull a b (seed i) = S := by
  have ht : Tiny S := hs.imp_right Or.inl
  obtain ⟨i,hi,a,b,ha,rfl⟩ := ht.cover
  rw [pull_card ha] at hs
  exact ⟨i,(seed_bounds hi).2.mp hs,a,b,ha,rfl⟩

end ConductorDescent.NineMotion.Middle.Pairs
