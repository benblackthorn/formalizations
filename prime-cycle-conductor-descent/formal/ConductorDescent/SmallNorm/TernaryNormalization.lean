module

public import ConductorDescent.SmallNorm.TernaryWitnesses

/-!
# Every projected inventory has a normalized template

For each set of phase parameters, verify the indicated template,
check the origins and compare both symbol lists with multiplicities.
The last step uses only the abstract property of a permutation.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Boundary

variable {X : Multiset ℂ} {k : ℕ}

/-- Check the witnessed template, distinct origins and equality of symbol multisets. -/
def Inventory.correct (a : Inventory) : Bool :=
  let n := a.witness % 256
  let v := a.witness / 256
  n < 60 && different v && ((template n).map (move v)).isPerm a.symbols

private theorem triangles_correct :
    ∀ i j l, (Inventory.triangles i j l).correct = true := by decide +kernel

private theorem pentagons_correct :
    ∀ i j, (Inventory.pentagons i j).correct = true := by decide +kernel

private theorem other_correct :
    (∀ i, (Inventory.exceptional i).correct = true) ∧
    (∀ i, (Inventory.fifth i).correct = true) ∧
    (∀ i, (Inventory.seventh i).correct = true) ∧
    (∀ i j, (Inventory.mixed i j).correct = true) := by decide +kernel

private theorem all_correct (a : Inventory) : a.correct = true := by
  cases a with
  | triangles i j l => exact triangles_correct i j l
  | pentagons i j => exact pentagons_correct i j
  | exceptional i => exact other_correct.1 i
  | fifth i => exact other_correct.2.1 i
  | seventh i => exact other_correct.2.2.1 i
  | mixed i j => exact other_correct.2.2.2 i j

theorem Projected.normalized (p : Projected k X) (hk : k ≠ 0) :
    ∃ n : ℕ, n < 60 ∧ Frame (template n) X := by
  obtain ⟨a, H, f⟩ := p.inventory hk
  have h := all_correct a
  simp only [Inventory.correct, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at h
  exact ⟨_, h.1.1, f.frame.change h.1.2 (template_small h.1.1) h.2⟩

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
