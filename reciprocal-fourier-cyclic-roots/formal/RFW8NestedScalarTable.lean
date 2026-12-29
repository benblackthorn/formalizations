module

public import RFW8NestedTableSuff
public import RFW8NestedSetCodes
public import RFW8NestedPureNecessary

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace RF.Central11.W8Nested

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat

/-- Index of the reflected row configuration. -/
@[expose] def reflectedRowTag (i : Fin 12) : Fin 12 :=
  match i.val with
  | 6 => 7
  | 7 => 6
  | 8 => 9
  | 9 => 8
  | 10 => 11
  | 11 => 10
  | _ => i

theorem row_tag_reflect (i : Fin 12) :
    (nestedRowTag i).image (fun x => -x) = nestedRowTag (reflectedRowTag i) := by
  fin_cases i <;> decide

private theorem row_code_h (i : Fin 12) (t x z h : K)
    (hz : RelativeZero (nestedRowCode i) t x z h) :
    h=5*t*(nestedRowCode i).e2 := by
  fin_cases i <;> exact center_h_from_two _ _ _ _ _ _ _ _ hz

/-- The six possible symmetric four-root sets at t=h=0.
Only two scalar coefficients are possible inputs to the next proof. -/
@[expose] def centeredRoots : Finset (Finset K) :=
  {{2,3,8,9},{2,4,7,9},{2,5,6,9},{3,4,7,8},{3,5,6,8},{4,5,6,7}}

export Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
  (chart_eq_iff)

export Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
  (chart_lookup)

private theorem centered_roots_necessary (x z : K) :
    validRoots 0 x z 0 → forcedRoots 0 x z 0 ∈ centeredRoots := by
  revert x z
  unfold validRoots
  decide +kernel

private theorem centered_asym_root (z : K) :
    validRoots 0 4 z 0 → forcedRoots 0 4 z 0 = {2,5,6,9} := by
  revert z
  unfold validRoots
  decide +kernel

private theorem centered_sym_table (i : Fin 6) (D : Finset K)
    (mem : D∈centeredRoots) :
    (⟨nestedRowTag ⟨i.val,by omega⟩,0,D⟩ : OneRepeatNormalizedChart) ∈
      nestedIntegerZeroTable := by
  have inc : centeredRoots.image (fun H : Finset K =>
      (⟨nestedRowTag ⟨i.val,by omega⟩,0,H⟩ : OneRepeatNormalizedChart)) ⊆
        nestedIntegerZeroTable := by
    simp only [Finset.image_subset_iff,chart_lookup,chart_eq_iff]
    fin_cases i <;> decide +kernel
  exact inc (Finset.mem_image_of_mem _ mem)

private theorem centered_asym_table (i : Fin 6) :
    (⟨nestedRowTag ⟨i.val+6,by omega⟩,0,{2,5,6,9}⟩ : OneRepeatNormalizedChart) ∈
      nestedIntegerZeroTable := by
  simp only [chart_lookup,chart_eq_iff]
  fin_cases i <;> decide +kernel

/-- Selected row tag outside the progression case. -/
@[expose] def nonProgressRow (i : Fin 5) : Finset K :=
  match i.val with
  | 0 => nestedRowTag 0
  | 1 => nestedRowTag 2
  | 2 => nestedRowTag 3
  | 3 => nestedRowTag 4
  | _ => nestedRowTag 5

/-- Only the exact field coefficient solutions are restored to the old
literal table. The membership test is not a determinant test. -/
private theorem nonprogress_table (i : Fin 5) (t x : K)
    (mem : (t,x)∈symScalarSolutions i) :
    (⟨nonProgressRow i,5*t*symP2 i,
      forcedRoots t x (symD4 i (t*t) x) (5*t*symP2 i)⟩ : OneRepeatNormalizedChart) ∈
      nestedIntegerZeroTable := by
  have inc : (symScalarSolutions i).image (fun p : K × K =>
      (⟨nonProgressRow i,5*p.1*symP2 i,
        forcedRoots p.1 p.2 (symD4 i (p.1*p.1) p.2) (5*p.1*symP2 i)⟩ :
        OneRepeatNormalizedChart)) ⊆ nestedIntegerZeroTable := by
    simp only [Finset.image_subset_iff,chart_lookup,chart_eq_iff]
    fin_cases i <;> decide +kernel
  exact inc (Finset.mem_image_of_mem _ mem)

/-- Decision procedure for the progression case of the quartic root conditions. -/
local instance progressionDec (u v : K) : Decidable (validRoots u v 0 (-u)) := by
  unfold validRoots
  infer_instance

/-- Scalar reconstruction in the universal arithmetic progression family.
Only t,x field coefficients are tested against their forced quartic, never
the full physical chart space or any determinant. -/
private theorem progression_table (t x : K) :
    t≠0 → validRoots t x 0 (-t) →
    (⟨nestedRowTag 1,-t,forcedRoots t x 0 (-t)⟩ : OneRepeatNormalizedChart) ∈
      nestedIntegerZeroTable := by
  revert t x
  simp only [chart_lookup,chart_eq_iff]
  decide +kernel

private theorem asym9_table (b : Bool) (t : K) (ht : t=4 ∨ t=7) :
    (⟨if b then nestedRowTag 11 else nestedRowTag 10, t,
       forcedRoots t 0 0 t⟩ : OneRepeatNormalizedChart) ∈
      nestedIntegerZeroTable := by
  simp only [chart_lookup,chart_eq_iff]
  cases b <;> rcases ht with h | h <;> rw [h] <;> decide +kernel

/-- The t=0 branch. Actual normalized row codes and the genuine
relative order-three identity force the six/single quartic families. -/
private theorem centered_table (i : Fin 12) (x z : K)
    (g : RelativeZero (nestedRowCode i) 0 x z 0)
    (valid : validRoots 0 x z 0) :
    (⟨nestedRowTag i,0,forcedRoots 0 x z 0⟩ : OneRepeatNormalizedChart) ∈
      nestedIntegerZeroTable := by
  fin_cases i
  · exact centered_sym_table 0 _ (centered_roots_necessary x z valid)
  · exact centered_sym_table 1 _ (centered_roots_necessary x z valid)
  · exact centered_sym_table 2 _ (centered_roots_necessary x z valid)
  · exact centered_sym_table 3 _ (centered_roots_necessary x z valid)
  · exact centered_sym_table 4 _ (centered_roots_necessary x z valid)
  · exact centered_sym_table 5 _ (centered_roots_necessary x z valid)
  · have hx := nonsymmetric_d2_from_three 6 3 10 0 0 x z 0 (by decide) g
    have hx' : x=4 := by simpa using hx
    rw [hx'] at valid ⊢
    rw [centered_asym_root z valid]
    exact centered_asym_table 0
  · have hx := nonsymmetric_d2_from_three 6 8 10 0 0 x z 0 (by decide) g
    have hx' : x=4 := by simpa using hx
    rw [hx'] at valid ⊢
    rw [centered_asym_root z valid]
    exact centered_asym_table 1
  · have hx := nonsymmetric_d2_from_three 7 7 10 3 0 x z 0 (by decide) g
    have hx' : x=4 := by simpa using hx
    rw [hx'] at valid ⊢
    rw [centered_asym_root z valid]
    exact centered_asym_table 2
  · have hx := nonsymmetric_d2_from_three 7 4 10 8 0 x z 0 (by decide) g
    have hx' : x=4 := by simpa using hx
    rw [hx'] at valid ⊢
    rw [centered_asym_root z valid]
    exact centered_asym_table 3
  · have hx := nonsymmetric_d2_from_three 9 3 7 7 0 x z 0 (by decide) g
    have hx' : x=4 := by simpa using hx
    rw [hx'] at valid ⊢
    rw [centered_asym_root z valid]
    exact centered_asym_table 4
  · have hx := nonsymmetric_d2_from_three 9 8 7 4 0 x z 0 (by decide) g
    have hx' : x=4 := by simpa using hx
    rw [hx'] at valid ⊢
    rw [centered_asym_root z valid]
    exact centered_asym_table 5

attribute [local irreducible] RelativeZero nestedIntegerZeroTable

/-- Complete necessary scalar classifier on the exact old twelve row
codes and the true monic quartic roots. The independent reflected row
condition comes from the actual row-reflection determinant theorem. -/
theorem nested_table_from_relative (i : Fin 12) (t x z h : K)
    (g : RelativeZero (nestedRowCode i) t x z h)
    (gr : RelativeZero (nestedRowCode (reflectedRowTag i)) t x z h)
    (valid : validRoots t x z h) :
    (⟨nestedRowTag i,h,forcedRoots t x z h⟩ : OneRepeatNormalizedChart) ∈
      nestedIntegerZeroTable := by
  by_cases ht : t=0
  · subst t
    have hh := row_code_h i 0 x z h g
    have hh' : h=0 := by simpa using hh
    clear hh
    subst h
    exact centered_table i x z g valid
  · fin_cases i
    · obtain ⟨hh,hz,mem⟩ := symmetric_from_relative 0 t x z h ht g valid
      rw [hh,hz]
      exact nonprogress_table 0 t x mem
    · obtain ⟨hh,hz⟩ := progression_from_relative t x z h ht g
      rw [hh,hz]
      exact progression_table t x ht (by simpa only [hh,hz] using valid)
    · obtain ⟨hh,hz,mem⟩ := symmetric_from_relative 1 t x z h ht g valid
      rw [hh,hz]
      exact nonprogress_table 1 t x mem
    · obtain ⟨hh,hz,mem⟩ := symmetric_from_relative 2 t x z h ht g valid
      rw [hh,hz]
      exact nonprogress_table 2 t x mem
    · obtain ⟨hh,hz,mem⟩ := symmetric_from_relative 3 t x z h ht g valid
      rw [hh,hz]
      exact nonprogress_table 3 t x mem
    · obtain ⟨hh,hz,mem⟩ := symmetric_from_relative 4 t x z h ht g valid
      rw [hh,hz]
      exact nonprogress_table 4 t x mem
    · exact (asym6_from_relative t x z h ht g).elim
    · exact (asym6_from_relative t x z h ht gr).elim
    · exact (asym7_from_relative t x z h ht g valid).elim
    · exact (asym7_from_relative t x z h ht gr valid).elim
    · obtain ⟨tcase,hh,hx,hz⟩ := asym9_from_relative t x z h ht g
      rw [hh,hx,hz]
      exact asym9_table false t tcase
    · obtain ⟨tcase,hh,hx,hz⟩ := asym9_from_relative t x z h ht gr
      rw [hh,hx,hz]
      exact asym9_table true t tcase

end RF.Central11.W8Nested
