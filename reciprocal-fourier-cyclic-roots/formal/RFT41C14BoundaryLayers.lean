module

public import RFT41C14BoundaryEntry

public section

open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split renaming digit → parityBit

/- Cardinalities, original zero sets, and both measured signs on
   the two disjoint bit layers. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
open RF.T41.Fourteen.PhysicalLength.Chirp
open scoped Classical

variable {q : ℂ}

theorem card_layers (U : Mask) :
    U.card = (layer U false).card + (layer U true).card := by
  have count {α : Type} [Fintype α] [DecidableEq α] (L : Finset α) :
      (∑ i : α, if i ∈ L then (1:ℕ) else 0) = L.card := by
    have e : Finset.univ.filter (fun i => i ∈ L) = L := by ext; simp
    rw [← Finset.sum_filter,e]
    simp
  rw [← count U,← count (layer U false),← count (layer U true),partition]
  simp only [mem_layer]

/-- Complex vector indexed by the seven residues. -/
abbrev Slice := K → ℂ
/-- Restriction of a vector to one parity layer. -/
@[expose] def part (x : Axis) (a : Bool) : Slice := fun t => x (label a t)
/-- Seven-term Fourier transform of a slice. -/
@[expose] def image (q : ℂ) (x : Slice) (i : K) := ∑ j : K, wave q i j * x j

theorem even_read (hq : IsPrimitiveRoot q 14) (x : Axis) (i : K) :
    read q x (label false i) =
      image q (part x false) i + image q (part x true) i := by
  rw [read,partition]
  simp [entry hq,code,parityBit,image,part]

theorem odd_read (hq : IsPrimitiveRoot q 14) (x : Axis) (i : K) :
    read q x (label true i) =
      image q (part x false) i - image q (part x true) i := by
  rw [read,partition]
  simp [entry hq,code,parityBit,image,part,sub_eq_add_neg,Finset.sum_neg_distrib]

theorem signs (hq : IsPrimitiveRoot q 14) (x : Axis) (i : K) :
    read q x (label false i) = image q (part x false + part x true) i ∧
    read q x (label true i) = image q (part x false - part x true) i := by
  rw [even_read hq,odd_read hq]
  simp only [image,Pi.add_apply,Pi.sub_apply,mul_add,mul_sub,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,and_self]

/-- Residues occurring in both parity layers. -/
@[expose] def Both (U : Mask) := layer U false ∩ layer U true

theorem both_zero (hq : IsPrimitiveRoot q 14) (U : Mask) (x : Axis)
    (h : ∀ i, read q x i ≠ 0 ↔ i ∉ U) (t : K) :
    t ∈ Both U ↔
      image q (part x false) t = 0 ∧ image q (part x true) t = 0 := by
  have same (i : Key) : i ∈ U ↔ read q x i = 0 := by
    constructor
    · intro hi
      exact Classical.byContradiction (fun ne => (h i).mp ne hi)
    · intro zero
      exact Classical.byContradiction (fun n => (h i).mpr n zero)
  rw [Both,Finset.mem_inter,mem_layer,mem_layer,same,same,even_read hq,odd_read hq]
  constructor
  · rintro ⟨a,b⟩
    have e := sub_eq_zero.mp b
    rw [e,← two_mul] at a
    have z := (mul_eq_zero.mp a).resolve_left (by norm_num)
    exact ⟨e.trans z,z⟩
  · rintro ⟨a,b⟩
    rw [a,b]
    simp

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
