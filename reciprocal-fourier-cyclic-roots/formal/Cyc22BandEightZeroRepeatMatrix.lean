module

public import Cyc22BandEightZeroRepeatInverse

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators Classical
open Legendre.Kary.Signed.Laurent.FourierNewton
open AdjFold.Twelve (phase signal dual inverse_left)

noncomputable section

namespace BandEight.ZeroRepeat

/-- Column residues absent from the union of the two key sets. -/
@[expose] def omittedCols (C N : Finset K) : Finset K := (C ∪ N)ᶜ

/-- Vector on the sum of the hole and minor row index sets. -/
@[expose] def slotVector (H Y : Finset K) (tail b : K → ℂ) : ↥H ⊕ ↥Y → ℂ
  | .inl v => tail v.val
  | .inr y => b y.val

private theorem signal_on (q : C22ProjectiveRoot) {Y : Finset K} {b : K → ℂ}
    (hb : ∀ y, y ∉ Y → b y = 0) (v : K) :
    signal q b v = ∑ y ∈ Y, b y * phase q (y*v) := by
  symm
  rw [signal]
  apply Finset.sum_subset (Finset.subset_univ Y)
  intro y _ hy
  rw [hb y hy, zero_mul]

private theorem dual_pack (q : C22ProjectiveRoot) (C N : Finset K)
    (sep : Disjoint C N) (b tail : K → ℂ) (z : K) :
    dual q (pack q C N b tail) z =
      (∑ v ∈ omittedCols C N, tail v * phase q (-(z*v))) +
      ∑ v ∈ N, (2 * signal q b v) * phase q (-(z*v)) := by
  have each (v : K) :
      pack q C N b tail v * phase q (-(z*v)) =
        (if v ∈ omittedCols C N then tail v * phase q (-(z*v)) else 0) +
        (if v ∈ N then (2 * signal q b v) * phase q (-(z*v)) else 0) := by
    by_cases hc : v ∈ C
    · have hn : v ∉ N := fun h => Finset.disjoint_left.mp sep hc h
      simp [pack, omittedCols, hc, hn]
    by_cases hn : v ∈ N <;> simp [pack, omittedCols, hc, hn]
  simp only [dual, each, Finset.sum_add_distrib]
  simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private theorem swap_short (q : C22ProjectiveRoot) (Y N : Finset K)
    {b : K → ℂ} (hb : ∀ y, y ∉ Y → b y = 0) (z : K) :
    (∑ v ∈ N, (2 * signal q b v) * phase q (-(z*v))) =
      ∑ y ∈ Y, (2 * ∑ v ∈ N, phase q (-(z*v)) * phase q (y*v)) * b y := by
  calc
    _ = ∑ v ∈ N, ∑ y ∈ Y, 2 * (phase q (-(z*v)) * phase q (y*v)) * b y := by
      apply Finset.sum_congr rfl
      intro v _
      rw [signal_on q hb, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ac_rfl
    _ = ∑ y ∈ Y, ∑ v ∈ N, 2 * (phase q (-(z*v)) * phase q (y*v)) * b y :=
      Finset.sum_comm
    _ = _ := by simp only [Finset.mul_sum, Finset.sum_mul]

private theorem correction (Y : Finset K) {b : K → ℂ}
    (hb : ∀ y, y ∉ Y → b y = 0) (z : K) :
    (∑ y ∈ Y, (if z = y then (11 : ℂ) else 0) * b y) = 11 * b z := by
  by_cases hz : z ∈ Y
  · rw [Finset.sum_eq_single_of_mem z hz]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
  · rw [hb z hz, mul_zero]
    exact Finset.sum_eq_zero fun y hy => by
      have ne : z ≠ y := fun e => hz (e.symm ▸ hy)
      simp [ne]

/-- A literal row of the subtype matrix is exactly the inverse system residual. -/
theorem matrix_row (q : C22ProjectiveRoot) (Z Y C N : Finset K)
    (sep : Disjoint C N) {b : K → ℂ} (hb : ∀ y, y ∉ Y → b y = 0)
    (tail : K → ℂ) (z : ↥Z) :
    (∑ j : ↥(omittedCols C N) ⊕ ↥Y,
      inverseEntry q Z (omittedCols C N) Y N z j * slotVector (omittedCols C N) Y tail b j) =
      dual q (pack q C N b tail) z.val - 11 * b z.val := by
  rw [Fintype.sum_sum_type]
  simp only [inverseEntry, slotVector]
  rw [Finset.sum_coe_sort (omittedCols C N) (fun v => phase q (-(z.val*v)) * tail v),
    Finset.sum_coe_sort Y (fun y =>
      (2 * ∑ v ∈ N, phase q (-(z.val*v)) * phase q (y*v) -
        if z.val = y then 11 else 0) * b y),
    dual_pack q C N sep, swap_short q Y N hb]
  simp only [sub_mul, Finset.sum_sub_distrib, correction Y hb]
  have htail :
      (∑ v ∈ omittedCols C N, phase q (-(z.val*v)) * tail v) =
        ∑ v ∈ omittedCols C N, tail v * phase q (-(z.val*v)) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [htail]
  ring

/-- The actual omission keys and minority keys carry a nonzero matrix kernel.
There is no cardinality or dimension assumption in the proof. -/
theorem kernel_of_signed_line (q : C22ProjectiveRoot) (X Y C N : Finset K)
    (sep : Disjoint C N) (a b : K → ℂ)
    (ha : ∀ z, z ∉ X → a z = 0) (hb : ∀ y, y ∉ Y → b y = 0)
    (hc : ∀ v ∈ C, signal q a v + signal q b v = 0)
    (hn : ∀ v ∈ N, signal q a v - signal q b v = 0)
    (nz : ∃ x, a x ≠ 0 ∨ b x ≠ 0) :
    ∃ g : ↥(omittedCols C N) ⊕ ↥Y → ℂ,
      (∃ j, g j ≠ 0) ∧
      ∀ z : ↥(Xᶜ), (∑ j, inverseEntry q Xᶜ (omittedCols C N) Y N z j * g j) = 0 := by
  let tail := signal q (a+b)
  let g := slotVector (omittedCols C N) Y tail b
  have rows := (signed_inverse q X C N sep b tail).mp ⟨a, ha, hc, hn, fun _ _ _ => rfl⟩
  refine ⟨g, ?_, ?_⟩
  · by_contra absent
    have bz (x : K) : b x = 0 := by
      by_cases h : x ∈ Y
      · by_contra bad
        exact absent ⟨.inr ⟨x,h⟩, bad⟩
      · exact hb x h
    have az (x : K) : a x = 0 := by
      have van : signal q a = 0 := by
        funext v
        change signal q a v = 0
        have bs : signal q b v = 0 := by simp [signal, bz]
        by_cases cv : v ∈ C
        · simpa only [bs, add_zero] using hc v cv
        by_cases nv : v ∈ N
        · simpa only [bs, sub_zero] using hn v nv
        have h : v ∈ omittedCols C N := by simp [omittedCols, cv, nv]
        have s : tail v = 0 := by
          by_contra bad
          exact absent ⟨.inl ⟨v,h⟩, bad⟩
        change signal q (a+b) v = 0 at s
        simpa only [signal_add_at, bs, add_zero] using s
      have e := inverse_left q a x
      rw [van] at e
      have z : (11 : ℂ) * a x = 0 := e.symm.trans (by simp [dual])
      exact (mul_eq_zero.mp z).resolve_left (by norm_num)
    obtain ⟨x, h | h⟩ := nz
    · exact h (az x)
    · exact h (bz x)
  · intro z
    rw [show g = slotVector (omittedCols C N) Y tail b from rfl,
      matrix_row q Xᶜ Y C N sep hb, rows z.val (Finset.mem_compl.mp z.property), sub_self]

end BandEight.ZeroRepeat

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
