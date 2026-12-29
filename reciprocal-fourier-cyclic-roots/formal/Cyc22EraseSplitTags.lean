module

public import Cyc22LengthTerms
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card

public section

/- Addresses 11b+12t mod 22, with the physical bit b first.
   The only finite bijection checks have 2 times 11 labels each. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split
open scoped BigOperators Classical

/-- Eleven position labels within each parity layer. -/
abbrev Key := Fin 11
/-- Numerical digit associated with a parity bit. -/
@[expose] def digit (b : Bool) : ℕ := if b then 1 else 0
/-- Integer lift combining parity and residue by multipliers eleven and twelve. -/
@[expose] def raw (b : Bool) (t : Key) := 11 * digit b + 12 * t.val
/-- Grid position with specified parity and residue modulo eleven. -/
@[expose] def tag (b : Bool) (t : Key) : G :=
  (⟨raw b t % 22,Nat.mod_lt _ (by decide)⟩ : Fin 22)
/-- Parity bit and residue recovered from the natural position representative. -/
@[expose] def peel (i : G) : Bool × Key :=
  (decide (i.val % 2 = 1),⟨i.val % 11,Nat.mod_lt _ (by decide)⟩)

theorem peel_tag : ∀ (b : Bool) (t : Key), peel (tag b t) = (b,t) := by decide

theorem tag_peel : ∀ i : G, tag (peel i).1 (peel i).2 = i := by decide

/-- Bijection between parity and residue pairs and the twenty-two positions. -/
@[expose] def address : Bool × Key ≃ G where
  toFun p := tag p.1 p.2
  invFun := peel
  left_inv p := peel_tag p.1 p.2
  right_inv i := tag_peel i

theorem two_sums {R : Type} [AddCommMonoid R] (f : G → R) :
    (∑ i : G, f i) = (∑ t : Key, f (tag false t)) + ∑ t : Key, f (tag true t) := by
  have e := Fintype.sum_equiv address (fun p => f (tag p.1 p.2)) f (fun _ => rfl)
  have bits : (Finset.univ : Finset Bool) = {false,true} := by decide
  rw [← e,Fintype.sum_prod_type,bits,Finset.sum_insert (by simp),Finset.sum_singleton]

/-- Set of keys present in the specified parity layer of a support. -/
@[expose] def layer (S : Finset G) (b : Bool) : Finset Key :=
  Finset.univ.filter (fun t => tag b t ∈ S)

theorem in_layer (S : Finset G) (b : Bool) (t : Key) :
    t ∈ layer S b ↔ tag b t ∈ S := by simp [layer]

theorem split_card (S : Finset G) :
    S.card = (layer S false).card + (layer S true).card := by
  have all_count : (∑ i : G, if i ∈ S then (1 : ℕ) else 0) = S.card := by
    have same : Finset.univ.filter (fun i : G => i ∈ S) = S := by ext; simp
    rw [← Finset.sum_filter,same]
    simp
  have part (b : Bool) :
      (∑ t : Key, if tag b t ∈ S then (1 : ℕ) else 0) = (layer S b).card := by
    rw [← Finset.sum_filter]
    simp [layer]
  rw [← all_count,two_sums,part false,part true]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split
end
