module

public import Cyc22EraseLiveArm

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo
open scoped BigOperators Classical
open Split (layer in_layer tag component shortWave)
open Split.Dyad (chi chi_add)

variable {q : ℂ} {R C : Finset G} {h w : G → ℂ} {l m : K11}

/-- Sum of the even and odd components at a key. -/
@[expose] def total (h : G → ℂ) (x : K11) := component h false x + component h true x

theorem total_wave (hq : IsPrimitiveRoot q 22) (h : G → ℂ) (j : K11) :
    shortWave q (total h) j = wave q h (tag false j) := by
  erw [← real_wave, Split.physical_split hq]
  simp [shortWave, total, mul_add, Finset.sum_add_distrib]

theorem two_waves (hq : IsPrimitiveRoot q 22) (line : Lines q R C h w)
    (ne : l ≠ m) (mask : holes C = {l,m}) (x : K11) :
    11 * total h x =
      chi q (-(x*l)) * wave q h (tag false l) +
      chi q (-(x*m)) * wave q h (tag false m) := by
  let f : K11 → ℂ := fun j => chi q (-(x*j)) * shortWave q (total h) j
  have restrict : (∑ j ∈ holes C, f j) = ∑ j, f j := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have on : j ∈ layer C false := by
      erw [holes, Finset.mem_compl, not_not] at hj
      exact hj
    have z : wave q h (tag false j) = 0 := by
      by_contra nz
      exact (Finset.mem_compl.mp ((line.2.2.1 _).mp nz)) ((in_layer C false j).mp on)
    dsimp only [f]
    rw [total_wave hq, z, mul_zero]
  have apart : l ∉ ({m} : Finset K11) := by simpa only [Finset.mem_singleton] using ne
  calc
    _ = ∑ j, f j := (Split.Trace.inverse11 hq (total h) x).symm
    _ = ∑ j ∈ holes C, f j := restrict.symm
    _ = _ := by
      rw [mask, Finset.sum_insert apart, Finset.sum_singleton]
      dsimp only [f]
      rw [total_wave hq, total_wave hq]

/-- Even wave value corrected by the inverse character phase. -/
@[expose] def charge (q : ℂ) (h : G → ℂ) (y : K11) : ℂ :=
  chi q (-y) * wave q h (tag false y)

theorem phased (hq : IsPrimitiveRoot q 22) (line : Lines q R C h w)
    (ne : l ≠ m) (mask : holes C = {l,m}) (x : K11) :
    11 * total h x =
      chi q ((1-x)*l) * charge q h l + chi q ((1-x)*m) * charge q h m := by
  have one (y : K11) : chi q ((1-x)*y) * charge q h y =
      chi q (-(x*y)) * wave q h (tag false y) := by
    rw [charge, ← mul_assoc, ← chi_add hq, show (1-x)*y + -y = -(x*y) by ring]
  rw [one l,one m]
  exact two_waves hq line ne mask x

theorem balanced (hq : IsPrimitiveRoot q 22) (r : PivotRows R) (line : Lines q R C h w)
    (ne : l ≠ m) (mask : holes C = {l,m}) : charge q h l + charge q h m = 0 := by
  have mem := Split.present (A := C) line.1 line.2.2.1
  have both := (crossed r 1).2.mpr rfl
  have z : total h 1 = 0 := by
    erw [total, Split.on_bit mem false 1 both.1, Split.on_bit mem true 1 both.2, add_zero]
  have eqn := phased hq line ne mask 1
  simp only [z, mul_zero, sub_self, zero_mul, chi_zero, one_mul] at eqn
  exact eqn.symm

theorem total_pivot (hq : IsPrimitiveRoot q 22) (r : PivotRows R) (c : Columns C)
    (line : Lines q R C h w) :
    (∑ x ∈ layer R true, total h x) = component h false 0 := by
  have mem := Split.present (A := C) line.1 line.2.2.1
  have key : 0 ∈ Split.vacant C := by
    change 0 ∈ Split.paired C
    rw [c.2]
    decide
  have z := Split.empty_key hq mem true 0 key
  simp only [shortWave, show (0 : Split.Key).val = 0 from rfl, pow_zero, one_pow, one_mul] at z
  have vanish : (∑ x ∈ layer R true, component h true x) = 0 := by
    calc
      _ = ∑ x, component h true x :=
        Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => Split.on_bit mem true x hx)
      _ = 0 := z
  have one : (∑ x ∈ layer R true, component h false x) = component h false 0 := by
    apply Finset.sum_eq_single_of_mem 0 ((crossed r 0).1.mpr rfl).2
    intro x hx ne
    exact Split.on_bit mem false x (fun on => ne ((crossed r x).1.mp ⟨on,hx⟩))
  simp only [total, Finset.sum_add_distrib, one, vanish, add_zero]

/-- Affine character sum with the zero key adjoined. -/
@[expose] def mass (q : ℂ) (M : Finset K11) (y : K11) : ℂ :=
  ∑ x ∈ insert 0 M, chi q ((1-x)*y)

theorem left_filter (hq : IsPrimitiveRoot q 22) (r : PivotRows R) (c : Columns C)
    (line : Lines q R C h w) (ne : l ≠ m) (mask : holes C = {l,m}) :
    mass q (rowKeys R) l ≠ mass q (rowKeys R) m := by
  have nz : component h false 0 ≠ 0 :=
    (line.1 _).mpr ((in_layer R false 0).mp ((crossed r 0).1.mpr rfl).1)
  have at0 : (insert 0 (rowKeys R) : Finset K11) = layer R true := by
    ext x
    rw [Finset.mem_insert]
    exact (row_rule r x).1.symm
  intro killed
  apply (mul_ne_zero (show (11 : ℂ) ≠ 0 by norm_num) nz)
  calc
    _ = ∑ x ∈ insert 0 (rowKeys R), 11 * total h x := by
      erw [← Finset.mul_sum,at0,total_pivot hq r c line]
    _ = mass q (rowKeys R) l * charge q h l + mass q (rowKeys R) m * charge q h m := by
      simp only [phased hq line ne mask, Finset.sum_add_distrib, mass,
        Finset.sum_mul]
    _ = 0 := by rw [killed, ← mul_add, balanced hq r line ne mask, mul_zero]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo
end
