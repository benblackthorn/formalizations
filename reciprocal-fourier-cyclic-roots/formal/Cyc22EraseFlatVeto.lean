module

public import Cyc22EraseFlatLines

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo.Flat
open scoped BigOperators Classical
open Split (tag layer in_layer shortWave component)
open Split.Dyad (chi)

variable {q : ℂ} {R C : Finset G} {h w : G → ℂ} {l m : K11}

theorem total_ne (e : EmptyRows R) (line : Lines q R C h w) : total h 0 ≠ 0 := by
  have mem := Split.present (A := C) line.1 line.2.2.1
  rcases unique_bit e 0 with ⟨on,off⟩ | ⟨off,on⟩
  · erw [total, Split.on_bit mem true 0 off, add_zero]
    exact (line.1 _).mpr ((in_layer R false 0).mp on)
  · erw [total, Split.on_bit mem false 0 off, zero_add]
    exact (line.1 _).mpr ((in_layer R true 0).mp on)

theorem left_centre (hq : IsPrimitiveRoot q 22) (e : EmptyRows R)
    (line : Lines q R C h w) (ne : l ≠ m) (mask : holes C = {l,m}) :
    wave q h (tag false l) + wave q h (tag false m) ≠ 0 := by
  have eqn := two_waves hq line ne mask 0
  simp only [zero_mul, neg_zero, chi_zero, one_mul] at eqn
  rw [← eqn]
  exact mul_ne_zero (by norm_num : (11 : ℂ) ≠ 0) (total_ne e line)

theorem vanish_sum (hq : IsPrimitiveRoot q 22) (e : EmptyRows R) (c : Columns C)
    (line : Lines q R C h w) : (∑ x ∈ layer R true, total h x) = 0 := by
  have mem := Split.present (A := C) line.1 line.2.2.1
  have key : 0 ∈ Split.vacant C := by
    change 0 ∈ Split.paired C
    rw [c.2]
    decide
  have z := Split.empty_key hq mem true 0 key
  simp only [shortWave, show (0 : Split.Key).val = 0 from rfl, pow_zero, one_pow, one_mul] at z
  calc
    _ = ∑ x ∈ layer R true, component h true x := by
      refine Finset.sum_congr rfl ?_
      intro x hx
      have disjoint : x ∉ layer R false := by
        rcases unique_bit e x with ⟨_,off⟩ | ⟨off,_⟩
        · exact (off hx).elim
        · exact off
      erw [total, Split.on_bit mem false x disjoint, zero_add]
    _ = ∑ x, component h true x :=
      Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => Split.on_bit mem true x hx)
    _ = 0 := z

theorem left_line (hq : IsPrimitiveRoot q 22) (e : EmptyRows R) (c : Columns C)
    (line : Lines q R C h w) (ne : l ≠ m) (mask : holes C = {l,m}) :
    freq q (layer R true) (-l) * wave q h (tag false l) +
    freq q (layer R true) (-m) * wave q h (tag false m) = 0 := by
  calc
    _ = ∑ x ∈ layer R true, 11 * total h x := by
      unfold freq
      erw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro x _
      have eqn (a b : K11) : -a*b = -(b*a) := by ring
      erw [eqn l x, eqn m x]
      exact (two_waves hq line ne mask x).symm
    _ = 0 := by erw [← Finset.mul_sum, vanish_sum hq e c line, mul_zero]

theorem minor (hq : IsPrimitiveRoot q 22) (e : EmptyRows R) (c : Columns C)
    (line : Lines q R C h w) (hl : l ∈ holes C) (hm : m ∈ holes C) :
    freq q (layer R true) (-l) * freq q (layer R true) (1-m) =
    freq q (layer R true) (-m) * freq q (layer R true) (1-l) := by
  have a := right_line hq e c line hl
  have b := right_line hq e c line hm
  let M := layer R true
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (entry_ne c line)
  calc
    _ = (component w true 0 * freq q M (-l) + component w true 1 * freq q M (1-l)) *
          freq q M (1-m) -
        (component w true 0 * freq q M (-m) + component w true 1 * freq q M (1-m)) *
          freq q M (1-l) := by dsimp only [M]; ring
    _ = _ := by simp only [M, a, b, zero_mul, sub_zero, mul_zero]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo.Flat
end
