module

public import Cyc22BandEight64NoHoleRowMount
public import Cyc22BandEight64FullSignedColumns

public section

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

local notation "F₁₁" => ZMod 11

private def pick (i j : Fin 30) : Fin 37 × F₁₁ :=
  match i.val with
  | 0 => if j.val = 5 then (31,1) else
      if j.val = 22 then (32,1) else (0,1)
  | 1 => if j.val = 6 then (31,7) else
      if j.val = 19 then (32,7) else (0,1)
  | 2 => if j.val = 7 then (31,6) else
      if j.val = 12 then (32,6) else (0,1)
  | 3 => if j.val = 8 then (31,3) else
      if j.val = 28 then (32,3) else (0,1)
  | 4 => if j.val = 9 then (31,2) else
      if j.val = 13 then (32,2) else (0,1)
  | 5 => if j.val = 0 then (31,10) else
      if j.val = 22 then (32,10) else (0,1)
  | 6 => if j.val = 1 then (31,4) else
      if j.val = 19 then (32,4) else (0,1)
  | 7 => if j.val = 2 then (31,5) else
      if j.val = 12 then (32,5) else (0,1)
  | 8 => if j.val = 3 then (31,8) else
      if j.val = 28 then (32,8) else (0,1)
  | 9 => if j.val = 4 then (31,9) else
      if j.val = 13 then (32,9) else (0,1)
  | 10 => if j.val = 26 then (33,1) else
      if j.val = 29 then (34,1) else (0,1)
  | 11 => if j.val = 23 then (35,1) else
      if j.val = 25 then (35,10) else (0,1)
  | 12 => if j.val = 2 then (36,1) else
      if j.val = 7 then (36,10) else (0,1)
  | 13 => if j.val = 4 then (36,4) else
      if j.val = 9 then (36,7) else (0,1)
  | 14 => if j.val = 15 then (33,4) else
      if j.val = 18 then (34,4) else (0,1)
  | 15 => if j.val = 14 then (35,6) else
      if j.val = 18 then (35,5) else (0,1)
  | 16 => if j.val = 20 then (34,9) else
      if j.val = 27 then (33,9) else (0,1)
  | 17 => if j.val = 21 then (33,6) else
      if j.val = 24 then (34,6) else (0,1)
  | 18 => if j.val = 14 then (34,7) else
      if j.val = 15 then (33,7) else (0,1)
  | 19 => if j.val = 1 then (36,3) else
      if j.val = 6 then (36,8) else (0,1)
  | 20 => if j.val = 16 then (34,2) else
      if j.val = 27 then (33,2) else (0,1)
  | 21 => if j.val = 17 then (35,9) else
      if j.val = 24 then (35,2) else (0,1)
  | 22 => if j.val = 0 then (36,2) else
      if j.val = 5 then (36,9) else (0,1)
  | 23 => if j.val = 11 then (33,8) else
      if j.val = 25 then (34,8) else (0,1)
  | 24 => if j.val = 17 then (34,5) else
      if j.val = 21 then (33,5) else (0,1)
  | 25 => if j.val = 11 then (33,3) else
      if j.val = 23 then (34,3) else (0,1)
  | 26 => if j.val = 10 then (35,7) else
      if j.val = 29 then (35,4) else (0,1)
  | 27 => if j.val = 16 then (35,8) else
      if j.val = 20 then (35,3) else (0,1)
  | 28 => if j.val = 3 then (36,6) else
      if j.val = 8 then (36,5) else (0,1)
  | 29 => if j.val = 10 then (34,10) else
      if j.val = 26 then (33,10) else (0,1)
  | _ => (0,1)

private def pass (i j : Fin 30) : Prop :=
  (evenCoeffs i).1 = (evenCoeffs j).1

private instance pass_dec (i j : Fin 30) : Decidable (pass i j) := by
  unfold pass
  infer_instance

/-- Soundness of the table is proved at the ordered pair itself.
The default value can only be used if it passes this same comparison. -/
private def covered (i : Fin 30) : Prop :=
  ∀ j, pass i j → (evenDict i ∩ evenDict j).card ≤ 2 →
    (pick i j).2 ≠ 0 ∧
    evenDict i = mount 0 (pick i j).2 (left (pick i j).1) ∧
    evenDict j = mount 0 (pick i j).2 (right (pick i j).1)

private instance covered_dec (i : Fin 30) : Decidable (covered i) := by
  unfold covered
  infer_instance

private theorem slice00 : covered 0 := by decide
private theorem slice01 : covered 1 := by decide
private theorem slice02 : covered 2 := by decide
private theorem slice03 : covered 3 := by decide
private theorem slice04 : covered 4 := by decide
private theorem slice05 : covered 5 := by decide
private theorem slice06 : covered 6 := by decide
private theorem slice07 : covered 7 := by decide
private theorem slice08 : covered 8 := by decide
private theorem slice09 : covered 9 := by decide
private theorem slice10 : covered 10 := by decide
private theorem slice11 : covered 11 := by decide
private theorem slice12 : covered 12 := by decide
private theorem slice13 : covered 13 := by decide
private theorem slice14 : covered 14 := by decide
private theorem slice15 : covered 15 := by decide
private theorem slice16 : covered 16 := by decide
private theorem slice17 : covered 17 := by decide
private theorem slice18 : covered 18 := by decide
private theorem slice19 : covered 19 := by decide
private theorem slice20 : covered 20 := by decide
private theorem slice21 : covered 21 := by decide
private theorem slice22 : covered 22 := by decide
private theorem slice23 : covered 23 := by decide
private theorem slice24 : covered 24 := by decide
private theorem slice25 : covered 25 := by decide
private theorem slice26 : covered 26 := by decide
private theorem slice27 : covered 27 := by decide
private theorem slice28 : covered 28 := by decide
private theorem slice29 : covered 29 := by decide

private theorem columns_covered (i : Fin 30) : covered i := by
  fin_cases i
  · exact slice00
  · exact slice01
  · exact slice02
  · exact slice03
  · exact slice04
  · exact slice05
  · exact slice06
  · exact slice07
  · exact slice08
  · exact slice09
  · exact slice10
  · exact slice11
  · exact slice12
  · exact slice13
  · exact slice14
  · exact slice15
  · exact slice16
  · exact slice17
  · exact slice18
  · exact slice19
  · exact slice20
  · exact slice21
  · exact slice22
  · exact slice23
  · exact slice24
  · exact slice25
  · exact slice26
  · exact slice27
  · exact slice28
  · exact slice29

theorem centered_columns {P N : Finset F₁₁}
    (p4 : P.card = 4) (n4 : N.card = 4)
    (ep : (∑ x ∈ P,x) = 0) (en : (∑ x ∈ N,x) = 0)
    (fit : (P ∩ N).card ≤ 2) (lead : quadraticRead P = quadraticRead N) :
    ∃ k : Fin 37, ∃ d : F₁₁, d ≠ 0 ∧ P = mount 0 d (left k) ∧ N = mount 0 d (right k) := by
  obtain ⟨i,rfl⟩ := evenDict_covers p4 ep
  obtain ⟨j,rfl⟩ := evenDict_covers n4 en
  have g : pass i j := by
    rw [pass,← evenDict_coeff i,← evenDict_coeff j]
    exact lead
  exact ⟨(pick i j).1,(pick i j).2,columns_covered i j g fit⟩

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
