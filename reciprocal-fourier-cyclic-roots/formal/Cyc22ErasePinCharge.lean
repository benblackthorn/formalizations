module

public import Cyc22EraseFlagsKernel
public import Cyc22EraseBlockRead

public section

/- All sums here are bilinear on the ORIGINAL labels.
   pad and tail have disjoint supports; fill in the parent
   RadialBlock namespace is their sum, not the zero extension. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.RadialBlock.Pin
open scoped BigOperators Classical

variable {q : ℂ} {A V : Finset G} {h w : G → ℂ}

/-- Zero extension of the pinned column vector. -/
abbrev pad (V : Finset G) (p : ↥V → ℂ) :=
  Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.fill V p

/-- Fixed complementary values with zero entries on the selected columns. -/
abbrev tail (q : ℂ) (V : Finset G) (h : G → ℂ) := RadialBlock.fill q V h 0

/-- Reciprocal target less the transform of the fixed complementary tail. -/
@[expose] def alpha (q : ℂ) (V : Finset G) (h : G → ℂ) (i : G) :=
  (h i)⁻¹ - fwd q (tail q V h) i

theorem off_pad (p : ↥V → ℂ) (i : G) (hi : i ∉ V) : pad V p i = 0 := by
  rw [pad,Flags.fill,Boundary.pad,dite_eq_right hi]

theorem at_pad (p : ↥V → ℂ) (i : ↥V) : pad V p i.val = p i :=
  congrFun (inside V p) i

theorem bilinear (line : Lines q A V h w) (z : G → ℂ) :
    (∑ i ∈ A, h i * fwd q z i) = ∑ j ∈ Vᶜ, wave q h j * z j := by
  have left : (∑ i ∈ A, h i * fwd q z i) = ∑ i : G, h i * fwd q z i := by
    apply Finset.sum_subset (Finset.subset_univ A)
    intro i _ no
    have zero : h i = 0 := by
      by_contra nz
      exact no ((line.1 i).mp nz)
    rw [zero,zero_mul]
  have right : (∑ j ∈ Vᶜ, wave q h j * z j) = ∑ j : G, wave q h j * z j := by
    apply Finset.sum_subset (Finset.subset_univ Vᶜ)
    intro j _ no
    have zero : wave q h j = 0 := by
      by_contra nz
      exact no ((line.2.2.1 j).mp nz)
    rw [zero,zero_mul]
  rw [left,right,← wave_read]
  simp only [fwd,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  simp only [phase,coeff,Nat.mul_comm]; ring

theorem left_null (line : Lines q A V h w) (p : ↥V → ℂ) :
    (∑ i ∈ A, h i * fwd q (pad V p) i) = 0 := by
  rw [bilinear line]
  apply Finset.sum_eq_zero
  intro j hj
  rw [off_pad p j (Finset.mem_compl.mp hj),mul_zero]

theorem charge (line : Lines q A V h w) :
    (∑ i ∈ A, h i * alpha q V h i) = (A.card : ℂ) - ((Vᶜ).card : ℂ) := by
  have first : (∑ i ∈ A, h i * (h i)⁻¹) = (A.card : ℂ) := by
    calc
      _ = ∑ _i ∈ A, (1 : ℂ) := Finset.sum_congr rfl
        (fun i hi => mul_inv_cancel₀ ((line.1 i).mpr hi))
      _ = _ := by simp
  have last : (∑ j ∈ Vᶜ, wave q h j * tail q V h j) = ((Vᶜ).card : ℂ) := by
    calc
      _ = ∑ _j ∈ Vᶜ, (1 : ℂ) := Finset.sum_congr rfl (forced line.2.2.1 0)
      _ = _ := by simp
  simp only [alpha,mul_sub,Finset.sum_sub_distrib]
  rw [first,bilinear line,last]

theorem heavy (line : Lines q A V h w) (p : ↥V → ℂ) :
    (∀ i ∈ A, h i * wave q (RadialBlock.fill q V h p) i = 1) ↔
    (∀ i ∈ A, fwd q (pad V p) i = alpha q V h i) := by
  have total : RadialBlock.fill q V h p = pad V p + tail q V h := by
    funext i
    by_cases hi : i ∈ V <;>
      simp only [Pi.add_apply,pad,tail,RadialBlock.fill,Flags.fill,Boundary.pad,hi,
        dite_true,dite_false,Pi.zero_apply,add_zero,zero_add]
  have atRow (i : G) :
      wave q (RadialBlock.fill q V h p) i = fwd q (pad V p) i + fwd q (tail q V h) i := by
    rw [total,← wave_read]
    exact map_add (readWave q i) _ _
  constructor
  · intro ok i hi
    have nz := (line.1 i).mpr hi
    rw [alpha,eq_sub_iff_add_eq,← atRow]
    apply mul_left_cancel₀ nz
    rw [ok i hi,mul_inv_cancel₀ nz]
  · intro ok i hi
    rw [atRow,ok i hi,alpha,sub_add_cancel,mul_inv_cancel₀ ((line.1 i).mpr hi)]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.RadialBlock.Pin
end
