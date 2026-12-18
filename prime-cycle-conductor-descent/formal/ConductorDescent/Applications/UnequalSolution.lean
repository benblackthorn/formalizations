module

public import ConductorDescent.Applications.UnequalCoefficients
import ConductorDescent.Applications.UnequalMass
public import ConductorDescent.Applications.UnequalReject
public import ConductorDescent.Applications.TwinIdentity

/-!
# Physical signs and the affine system

One directed equation is read at each nonzero lag.
The two mass equations complete the system.
-/

public section

namespace ConductorDescent.Unequal

open Motion DigitCheck

open Triples
open Progression (Coeffs)
open Twin (Signs corr norm)

/-- Linear contribution of one sign word. -/
@[expose]
def action (A X : Part) (u : Coeffs) (t : ZMod 29) :=
  corr (ink A) u t - corr u (ink X) t

/-- Mass and directed equations before adjoining the constant coordinate. -/
structure Law (A X Z : Part) (u v : Coeffs) : Prop where
  left : ∑ i, u i = -1
  right : ∑ i, v i = 1
  equation : ∀ t, action Z A v t + action A X u t =
    norm (ink A) t + norm (ink A) t + norm (ink X) t + norm (ink Z) t

/-- Data tested after restoring the two masks at label two. -/
structure Test (A X Z : Part) (u v : Coeffs) (n : ℕ) : Prop where
  nineteen : (A ∪ Z)ᶜ.card = 19
  other : (A ∪ X)ᶜ.card = n
  first : Signs (A ∪ X)ᶜ u
  second : Signs (A ∪ Z)ᶜ v
  law : Law A X Z u v

variable {p w n d : ℕ} {u v : Coeffs} {A X Z : ℕ → ℕ}

theorem outside_read (hp : p < w) (A X : ℕ → ℕ) :
    read (outside w A X) p = (read A p ∪ read X p)ᶜ := by
  ext i
  rw [mem_read, Finset.mem_compl, Finset.mem_union, mem_read, mem_read,
    outside, OddCatalog.small_eq, Nat.testBit_xor, mask_bit hp, Nat.testBit_or]
  simp

theorem action_sum (A X : Part) (u : Coeffs) (t : ZMod 29) :
    (∑ i, entry A X t i * u i) = action A X u t := by
  rw [action, ← Twin.opposite u (ink A), corr, corr, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [entry, sub_eq_add_neg i t, mul_comm, mul_sub]

private theorem solved_system (hp : p < w)
    (h : Test (read A p) (read X p) (read Z p) u v n) :
    Satisfies w p (19 + n + 1) 30 (system w n A X Z)
      (vector (outside w A Z) (outside w A X) p n u v) := by
  have hf := (congrArg Finset.card (outside_read hp A Z)).trans h.nineteen
  have hg := (congrArg Finset.card (outside_read hp A X)).trans h.other
  have hu := (outside_read hp A X).symm ▸ h.first
  have hv := (outside_read hp A Z).symm ▸ h.second
  intro i hi
  rw [system]
  split
  · rename_i ht
    have ht' : i + 1 ≤ 29 := by omega
    rw [row_value hf hg hu hv _ (entry (read Z p) (read A p) (i + 1 : ℕ))
      (entry (read A p) (read X p) (i + 1 : ℕ))
      (fun _ hj => lag_low hp hj ht' hf) (fun _ hj => lag_mid hp hj ht' hg),
      action_sum, action_sum, lag_end, h.law.equation, add_neg_cancel]
  split
  · exact left_mass hf hg hu hv hp h.law.left
  exact right_mass hf hg hu hv hp h.law.right

theorem Test.reject (h : Test (read A p) (read X p) (read Z p) u v n) (hp : p < w)
    (hh : solved w (19 + n) d (system w n A X Z) = true) : False := by
  have hf := (congrArg Finset.card (outside_read hp A Z)).trans h.nineteen
  have hg := (congrArg Finset.card (outside_read hp A X)).trans h.other
  have hu := (outside_read hp A X).symm ▸ h.first
  have hv := (outside_read hp A Z).symm ▸ h.second
  exact Unequal.reject (solved_system hp h) hp (last _ _ _ _ _ _)
    (fun j _ => sign hf hg hu hv j) hh

end ConductorDescent.Unequal
