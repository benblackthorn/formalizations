module

public import Cyc22TwelveSite
public import Mathlib.Data.Finset.Card

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

/-- Doubled column residue and ordered pair of missing residues. -/
structure ColumnFrame (V : Shore) where
  /-- Unique residue represented in both column parities. -/
  u : K
  /-- First of the two absent column residues. -/
  a : K
  /-- Second of the two absent column residues. -/
  b : K
  apart : a ≠ b
  doubled : keys V 0 ∩ keys V 1 = {u}
  missing : (keys V 0 ∪ keys V 1)ᶜ = {a,b}

theorem column_frame {V : Shore} (h10 : V.card = 10) (hd : doubles V = 1) :
    Nonempty (ColumnFrame V) := by
  have hi : (keys V 0 ∩ keys V 1).card = 1 := (key_inter V).trans hd
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp hi
  have h := Finset.card_union_add_card_inter (keys V 0) (keys V 1)
  rw [hi, key_total, h10] at h
  have hc : ((keys V 0 ∪ keys V 1)ᶜ).card = 2 := by
    rw [Finset.card_compl]
    have hh : Fintype.card K = 11 := by simp [K, ZMod.card]
    change Fintype.card K - _ = 2
    omega
  obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp hc
  exact ⟨⟨u,a,b,hab,hu,he⟩⟩

namespace ColumnFrame
variable {V : Shore} (c : ColumnFrame V)

/-- Scaled displacement from the doubled column residue. -/
@[expose] def toKey (w x : K) : K := w*(x-c.u)
/-- Column residue recovered from its scaled displacement. -/
@[expose] def fromKey (w v : K) : K := c.u + v/w
/-- Normalized coordinate of the first missing column. -/
@[expose] def left (w : K) : K := c.toKey w c.a
/-- Normalized coordinate of the second missing column. -/
@[expose] def right (w : K) : K := c.toKey w c.b
/-- Parity sign read in the normalized column coordinates. -/
@[expose] def bias (w v : K) : ℂ :=
  if c.fromKey w v ∈ keys V 0 then 1 else -1

theorem to_from {w : K} (hw : w ≠ 0) (v : K) : c.toKey w (c.fromKey w v) = v := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  unfold toKey fromKey
  field_simp
  ring

theorem from_to {w : K} (hw : w ≠ 0) (x : K) : c.fromKey w (c.toKey w x) = x := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  unfold toKey fromKey
  field_simp
  ring

theorem to_inj {w : K} (hw : w ≠ 0) : Function.Injective (c.toKey w) :=
  fun x y h => (c.from_to hw x).symm.trans ((congrArg (c.fromKey w) h).trans (c.from_to hw y))

theorem full (x : K) : x ∈ keys V 0 ∪ keys V 1 ↔ x ≠ c.a ∧ x ≠ c.b := by
  have he := congrArg (fun T : Finset K => x ∈ T) c.missing
  change (x ∈ (keys V 0 ∪ keys V 1)ᶜ) = (x ∈ ({c.a,c.b} : Finset K)) at he
  rw [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton] at he
  exact ⟨fun h => not_or.mp (by rw [← he]; exact not_not.mpr h),
    fun h => not_not.mp (by rw [he]; exact not_or.mpr h)⟩

theorem double_mem : c.u ∈ keys V 0 ∧ c.u ∈ keys V 1 :=
  Finset.mem_inter.mp (by rw [c.doubled]; exact Finset.mem_singleton_self _)

theorem separated {w : K} (hw : w ≠ 0) :
    c.left w ≠ 0 ∧ c.right w ≠ 0 ∧ c.left w ≠ c.right w := by
  have z : c.toKey w c.u = 0 := by simp [toKey]
  have h := (c.full c.u).mp (Finset.mem_union.mpr (Or.inl c.double_mem.1))
  exact ⟨fun e => h.1.symm (c.to_inj hw (e.trans z.symm)),
    fun e => h.2.symm (c.to_inj hw (e.trans z.symm)),
    fun e => c.apart (c.to_inj hw e)⟩

end ColumnFrame

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
