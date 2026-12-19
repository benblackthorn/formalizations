module

public import WalshRank

import WGateExamples
import WSolution

/-! # Applications of the gate and correlation estimates to one-bit tables -/

public section
noncomputable section
open Classical

namespace WalshRank.Examples

open Gates

/-- The two children test bit equality and whether the row bit is one. -/
@[expose] def gateExampleChildren (i : Fin 2) : Table 1 :=
  if i = 0 then fun x y => phase (x 0 = y 0)
  else fun x _ => phase (x 0 = 1)

private theorem children_sign (i : Fin 2) : IsSign (gateExampleChildren i) := by
  by_cases hi : i = 0
  · simpa [gateExampleChildren, hi] using
      (Verified.equality 1 (ZMod 2) (fun x => x 0) (fun y => y 0)).1
  · simpa [gateExampleChildren, hi] using
      (Verified.rectangle 1 (fun x => x 0 = 1) (fun _ => True)).1

/-- The OR of the two one-bit leaves has the stated probabilistic rank bound. -/
theorem gate_applied :
    PRank (gate gateExampleChildren) (2 ^ (128 * 1 * (1 + 1 + 1))) (1 / 3) :=
  Verified.gate 1 2 1 1 gateExampleChildren le_rfl (by decide) children_sign
    (fun i => Gates.Examples.exact_prank (gateExampleChildren i) (by norm_num))

/-- The explicit row and column weights satisfy the correlation bound for both outputs. -/
theorem weights_applied :
    let a : (Word 1 → ℝ) := fun x => if x 0 = 0 then 1 / 2 else 1
    let b : (Word 1 → ℝ) := fun y => if y 0 = 0 then -(1 / 3) else 2 / 3
    let f := gate gateExampleChildren
    |corr (fun x y => a x * b y * f x y)| ≤ 1 ∧
      |corr (fun x y => a x * b y * ((1 - f x y) / 2))| ≤ 1 := by
  intro a b f
  have ha : ∀ x, |a x| ≤ 1 := by
    intro x
    dsimp only [a]
    split_ifs <;> norm_num
  have hb : ∀ y, |b y| ≤ 1 := by
    intro y
    dsimp only [b]
    split_ifs <;> norm_num
  have hf : IsSign f := by
    intro x y
    unfold f gate phase
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  exact Verified.weights 1 2 1 (fun g hg _ => (Verified.sign 1 g hg).2.2)
    (by decide) f hf (Gates.Examples.exact_prank f (by norm_num)) a b ha hb

/-- With only the first child marked, isolation fails with probability at most one eighth. -/
theorem isolation_applied :
    ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℝ) (s : Ω → Fin (32 * 1) → Finset (Fin 2)),
      (∀ ω, 0 ≤ p ω) ∧ (∑ ω, p ω) = 1 ∧
      (∑ ω, if hit (L := 1) (s ω) {0} then 0 else p ω) ≤ 1 / 8 := by
  obtain ⟨Ω, inst, p, s, hp, hsum, hhit⟩ := Verified.isolation 2 1 le_rfl (by decide)
  exact ⟨Ω, inst, p, s, hp, hsum, hhit {0} (Finset.singleton_nonempty _)⟩

/-- The singleton subsets give the rank bound and evaluate the OR at the entry
with both bits one. -/
theorem evaluate_applied :
    let s : (Fin 32 → Finset (Fin 2)) := fun j => if j = 0 then {0} else {1}
    let M : (Fin 2 → CM 1) := fun i => liftTable (gateExampleChildren i)
    (evaluate (L := 1) s M).rank ≤ 2 ^ (128 * 1 * (1 + 1 + 1)) ∧
      evaluate (L := 1) s M 1 1 = (gate gateExampleChildren 1 1 : ℂ) := by
  intro s M
  have he := Verified.evaluate 1 2 1 1 s M le_rfl (by decide)
    (fun i => Gates.Examples.matrix_rank_le_two (M i))
  refine ⟨he.1, he.2 gateExampleChildren 1 1 children_sign (fun _ => rfl) ?_⟩
  intro A _
  have hmark (i : Fin 2) : gateExampleChildren i 1 1 = -1 := by
    by_cases hi : i = 0 <;> simp [gateExampleChildren, hi, phase]
  exact ⟨0, by simp [A, hmark, s]⟩

end WalshRank.Examples
