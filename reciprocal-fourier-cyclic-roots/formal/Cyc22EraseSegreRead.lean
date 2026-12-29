module

import Cyc22EraseBlockFlip
public import Cyc22EraseOriginalReceipt

public section

/- The marks are read on one common Segre chart. The scale may
   vary with the mark and is not inferred from a norm. -/
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.RadialBlock
  renaming double_at → twice_at

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
open scoped BigOperators Classical

attribute [local irreducible] roster

variable {S : Type} [CommRing S] [Algebra ℂ S] {q : ℂ}
variable {F : G → G → S} {k : ↥(roster q)} {p : S →ₐ[ℂ] ℂ}

/-- Pointwise Segre factorization by a pair of marked lines and a nonzero scale. -/
@[expose] def SegreRead (F : G → G → S) (k : ↥(roster q)) (p : S →ₐ[ℂ] ℂ) : Prop :=
  ∃ h w : G → ℂ, Lines q k.val.1 k.val.2 h w ∧
    ∃ α : ℂ, α ≠ 0 ∧ ∀ i j : G, p (F i j) = α * wave q w i * h j

/-- Negative-frequency evaluation of the chosen column at a complex point. -/
@[expose] def columnRead (q : ℂ) (F : G → G → S) (p : S →ₐ[ℂ] ℂ) (j v : G) : ℂ :=
  wave q (fun i => p (F i j)) (-v)

theorem segre_transform (hq : IsPrimitiveRoot q 22) {h w : G → ℂ} {α : ℂ}
    (read : ∀ i j : G, p (F i j) = α * wave q w i * h j) (j v : G) :
    columnRead q F p j v = (α * h j) * (w v * 22) := by
  unfold columnRead
  calc
    _ = (α * h j) * wave q (wave q w) (-v) := by
      rw [← wave_read q (fun i => p (F i j)),← wave_read q (wave q w)]
      unfold fwd
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only
      rw [read i j]
      ring
    _ = _ := by rw [twice_at hq w (-v),neg_neg]

theorem SegreRead.rectangle (a : SegreRead F k p) (hq : IsPrimitiveRoot q 22)
    (j v : G) : columnRead q F p j v ≠ 0 ↔ j ∈ k.val.1 ∧ v ∈ k.val.2 := by
  obtain ⟨h,w,line,α,nz,read⟩ := a
  rw [segre_transform hq read]
  constructor
  · intro n
    constructor
    · apply (line.1 j).mp
      intro no
      exact n (by rw [no,mul_zero,zero_mul])
    · apply (line.2.1 v).mp
      intro no
      exact n (by rw [no,zero_mul,mul_zero])
  · rintro ⟨hj,hv⟩
    exact mul_ne_zero (mul_ne_zero nz ((line.1 j).mpr hj))
      (mul_ne_zero ((line.2.1 v).mpr hv) (by norm_num))

theorem SegreRead.diagonal (a : SegreRead F k p) (i : G) : p (F i i) = 0 := by
  obtain ⟨h,w,line,α,_,read⟩ := a
  rw [read i i]
  by_cases mem : i ∈ k.val.1
  · have z : wave q w i = 0 := by
      by_contra ne
      exact Finset.mem_compl.mp ((line.2.2.2 i).mp ne) mem
    rw [z,mul_zero,zero_mul]
  · have z : h i = 0 := by
      by_contra ne
      exact mem ((line.1 i).mp ne)
    rw [z,mul_zero]

theorem SegreRead.first (a : SegreRead F k p) (hq : IsPrimitiveRoot q 22)
    (j : G) : j ∈ k.val.1 ↔ ∃ v, columnRead q F p j v ≠ 0 := by
  have cv := ((member q k.val.1 k.val.2).mp k.property).2.1
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < k.val.2.card by rw [cv]; decide)
  exact ⟨fun hj => ⟨v,(a.rectangle hq j v).mpr ⟨hj,hv⟩⟩,
    fun ⟨u,hu⟩ => ((a.rectangle hq j u).mp hu).1⟩

theorem SegreRead.second (a : SegreRead F k p) (hq : IsPrimitiveRoot q 22)
    (v : G) : v ∈ k.val.2 ↔ ∃ j, columnRead q F p j v ≠ 0 := by
  have ca := ((member q k.val.1 k.val.2).mp k.property).1
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < k.val.1.card by rw [ca]; decide)
  exact ⟨fun hv => ⟨j,(a.rectangle hq j v).mpr ⟨hj,hv⟩⟩,
    fun ⟨i,hi⟩ => ((a.rectangle hq i v).mp hi).2⟩

theorem segre_distinct (hq : IsPrimitiveRoot q 22)
    {pts : ↥(roster q) → S →ₐ[ℂ] ℂ} (image : ∀ i, SegreRead F i (pts i)) :
    Function.Injective pts := by
  intro k l eqn
  apply Subtype.ext
  apply Prod.ext
  · apply Finset.ext
    intro j
    rw [(image k).first hq j,(image l).first hq j,eqn]
  · apply Finset.ext
    intro v
    rw [(image k).second hq v,(image l).second hq v,eqn]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
