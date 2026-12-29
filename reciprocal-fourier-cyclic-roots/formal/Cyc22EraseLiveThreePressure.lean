module

public import Cyc22EraseLiveThreeWave

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

/- The row sign and the 11 correction before imposing the number of repeats. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree
open scoped BigOperators Classical
open Split.Dyad

/-- Residues with both lifts present. -/
@[expose] def doubled (A : Finset G) : Finset Axis :=
  Finset.univ.filter (fun x => ev x ∈ A ∧ od x ∈ A)
/-- Residues with neither lift present. -/
@[expose] def missed (A : Finset G) : Finset Axis :=
  Finset.univ.filter (fun x => ev x ∉ A ∧ od x ∉ A)
/-- Residues represented by the odd lift alone. -/
@[expose] def alone (A : Finset G) : Finset Axis :=
  Finset.univ.filter (fun x => ev x ∉ A ∧ od x ∈ A)
/-- Residues whose odd lifts lie in the support. -/
@[expose] def short (V : Finset G) : Finset Axis :=
  Finset.univ.filter (fun j => od j ∈ V)
/-- Residues whose even lifts are missing from the support. -/
@[expose] def holes (V : Finset G) : Finset Axis :=
  Finset.univ.filter (fun j => ev j ∉ V)

theorem outside {f : G → ℂ} {A : Finset G} {i : G}
    (s : ExactSupport f A) (out : i ∉ A) : f i = 0 := by
  by_contra hn
  exact out ((s i).mp hn)

variable {q : ℂ} {A V : Finset G} {h w : G → ℂ}

theorem selected_zero (line : Lines q A V h w) {k : G} (hk : k ∈ A) :
    wave q w k = 0 :=
  outside line.2.2.2 (fun hc => Finset.mem_compl.mp hc hk)

theorem on_P (hq : IsPrimitiveRoot q 22) (line : Lines q A V h w)
    {x : Axis} (hx : x ∈ doubled A) :
    beam q (hi w) x = 0 := by
  obtain ⟨e,o⟩ := (Finset.mem_filter.mp hx).2
  have a := selected_zero line e
  have b := selected_zero line o
  rw [even_wave hq] at a
  rw [odd_wave hq] at b
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
  calc
    _ = (beam q (lo w) x + beam q (hi w) x) -
        (beam q (lo w) x - beam q (hi w) x) := by ring
    _ = _ := by rw [a,b]; ring

theorem on_Q (hq : IsPrimitiveRoot q 22) (line : Lines q A V h w)
    {x : Axis} (hx : x ∈ missed A) :
    beam q (lo (wave q h)) (-x) = 0 := by
  obtain ⟨e,o⟩ := (Finset.mem_filter.mp hx).2
  rw [inverse_even hq,lo,hi,outside line.1 e,outside line.1 o]
  ring

theorem M_value (hq : IsPrimitiveRoot q 22) (line : Lines q A V h w)
    {x : Axis} (hx : x ∈ alone A) :
    lo (wave q w) x = 2 * beam q (hi w) x := by
  have a := selected_zero line (Finset.mem_filter.mp hx).2.2
  rw [odd_wave hq] at a
  rw [lo,even_wave hq,sub_eq_zero.mp a]
  ring

theorem omitted (line : Lines q A V h w)
    {j : Axis} (hj : j ∉ holes V) : lo (wave q h) j = 0 := by
  apply outside line.2.2.1
  exact fun hc => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_compl.mp hc⟩)

theorem at_hole (hq : IsPrimitiveRoot q 22) (line : Lines q A V h w)
    {j : Axis} (hj : j ∈ holes V) :
    beam q (lo (wave q w)) (-j) = 11 * hi w j := by
  have a : lo w j = 0 := outside line.2.1 (Finset.mem_filter.mp hj).2
  rw [inverse_even hq,a,zero_add]

theorem pairing (q : ℂ) (a b : Axis → ℂ) :
    (∑ x : Axis, a x * beam q b (-x)) = ∑ j : Axis, beam q a (-j) * b j := by
  unfold beam
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro x _
  rw [neg_mul,neg_mul,mul_comm j x]
  ring

theorem pressure (hq : IsPrimitiveRoot q 22) (line : Lines q A V h w) :
    2 * (∑ x ∈ alone A, beam q (hi w) x * beam q (lo (wave q h)) (-x)) =
      11 * ∑ j ∈ short V ∩ holes V, hi w j * lo (wave q h) j := by
  let U := beam q (hi w)
  let R := lo (wave q h)
  let W := lo (wave q w)
  calc
    _ = ∑ x : Axis, W x * beam q R (-x) := by
      rw [Finset.mul_sum,alone,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases e : ev x ∈ A
      · have z : W x = 0 := selected_zero line e
        simp [e,z]
      by_cases o : od x ∈ A
      · have y : W x = 2 * U x :=
          M_value hq line (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,o⟩)
        rw [ite_eq_left (show ev x ∉ A ∧ od x ∈ A from ⟨e,o⟩),y,mul_assoc]
      · have z : beam q R (-x) = 0 :=
          on_Q hq line (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,o⟩)
        rw [ite_eq_right (show ¬(ev x ∉ A ∧ od x ∈ A) from fun m => o m.2),z,mul_zero]
    _ = ∑ j : Axis, beam q W (-j) * R j := pairing q W R
    _ = _ := by
      rw [Finset.mul_sum]
      symm
      trans ∑ j ∈ short V ∩ holes V, beam q W (-j) * R j
      · apply Finset.sum_congr rfl
        intro j hj
        have e : beam q W (-j) = 11 * hi w j := at_hole hq line (Finset.mem_inter.mp hj).2
        rw [e,mul_assoc]
      · apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ out
        by_cases b : j ∈ holes V
        · have no : od j ∉ V := fun y =>
            out (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,y⟩,b⟩)
          have e : beam q W (-j) = 11 * hi w j := at_hole hq line b
          rw [e,hi,outside line.2.1 no,mul_zero,zero_mul]
        · have e : R j = 0 := omitted line b
          rw [e,mul_zero]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree
end
