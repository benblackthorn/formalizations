module

import Cyc22LiveMove
public import Cyc22L198MaskWave
public import Mathlib.Data.Fintype.BigOperators

public section

open Cyc22.LengthInterface.Boundary renaming freq_mem → in_freqZeros

namespace RF.CyclicRootRoles.At22.Literal
open scoped BigOperators Classical
open Cyc22.LengthInterface (coeff subFourier wave ExactSupport Lines freqZeros Live roster)
open Cyc22.LengthInterface.Erasure.Moving
  (fwd reflected reflectedComplement wave_inverse wave_reverse wave_read u0)
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags (K dim read_rank)
open CompareAtlas (primitive)
noncomputable section
variable {I V : Finset G} {w h : Vec} {d : Weight}

/-- Coordinate component of a tagged coefficient function. -/
abbrev leftPart (d : Weight) : Vec := fun i => d (.inl i)
/-- Fourier component of a tagged coefficient function. -/
abbrev rightPart (d : Weight) : Vec := fun j => d (.inr j)
/-- Covector formed from a coordinate part and its negated reflected transform. -/
@[expose] def covector (h : Vec) : Weight := Sum.elim h (fun j => -R h j)

theorem co_freq (h : Vec) (j : G) :
    covector h (.inr j) = u0 zeta h j := by
  change -(F h (-j) / 22) = -(wave zeta h (-j)) / 22
  rw [F_read, neg_div]

theorem covector_zero : covector 0 = 0 := by
  have rz : R 0 = 0 := by
    apply F_inj
    rw [FR, F_zero]
  funext m
  rcases m with i | j
  · rfl
  change -(R 0 j) = 0
  simp only [rz, Pi.zero_apply, neg_zero]

theorem covector_nonzero (nh : h ≠ 0) : covector h ≠ 0 := by
  exact fun e => nh (congrArg leftPart e)

theorem covector_smul (a : ℂ) (x : Vec) :
    covector (a • x) = a • covector x := by
  funext m
  rcases m with i | j
  · rfl
  change -(R (a • x) j) = a * -R x j
  rw [R_smul, mul_neg]; rfl

/- The dependence has the transpose phase, still positive, not a
   conjugate. Inverting it introduces the negative-index involution. -/
theorem expand (d : Weight) (i : G) :
    (∑ m : Mark, d m * coefficient m i) = leftPart d i + F (rightPart d) i := by
  rw [Fintype.sum_sum_type, F_read, wave]
  apply congrArg₂ (· + ·)
  · simp [coefficient, leftPart, mul_ite]
  apply Finset.sum_congr rfl
  intro j _
  change d (.inr j) * zeta^(j.val*i.val) = zeta^(i.val*j.val) * d (.inr j)
  rw [Nat.mul_comm, mul_comm]

theorem determined (dep : dependence d) : d = covector (leftPart d) := by
  have eq : F (rightPart d) = -leftPart d := by
    funext i
    have t := dep i
    rw [expand, add_comm] at t
    change F (rightPart d) i = -(leftPart d i)
    calc
      _ = F (rightPart d) i + leftPart d i - leftPart d i := by rw [add_sub_cancel_right]
      _ = _ := by rw [t, zero_sub]
  have eq' : rightPart d = -R (leftPart d) := by
    apply F_inj
    rw [F_neg, FR, eq]
  funext m
  rcases m with i | j
  · rfl
  exact congrFun eq' j

theorem is_relation (x : Vec) : dependence (covector x) := by
  intro i
  rw [expand]
  change x i + F (-(R x)) i = 0
  rw [F_neg, FR]
  exact add_neg_cancel _

theorem cov_zero (x : Vec) (j : G) : covector x (.inr j) = 0 ↔ F x (-j) = 0 := by
  change -(R x j) = 0 ↔ _
  rw [neg_eq_zero, R_zero_iff]

theorem dual_mem_iff :
    (∀ m : Mark, ¬ selected (address (I,V)) m → covector h m = 0) ↔
    h ∈ K zeta V I := by
  constructor
  · intro off
    constructor
    · exact fun i hi => off (.inl i) hi
    intro j hj
    have offFreq : -j ∉ freqZeros V := by
      rw [in_freqZeros, neg_neg, not_not]
      exact hj
    have e := (cov_zero h (-j)).mp (off (.inr (-j)) offFreq)
    rwa [neg_neg] at e
  intro hh m out
  rcases m with i | j
  · exact hh.1 i out
  change j ∉ freqZeros V at out
  rw [in_freqZeros, not_not] at out
  exact (cov_zero h j).mpr (hh.2 _ out)

theorem support_iff :
    supportAt (address (I,V)) (covector h) ↔
    ExactSupport h I ∧ ExactSupport (wave zeta h) Vᶜ := by
  rw [← F_read]
  constructor
  · intro t
    refine ⟨fun i => t (.inl i), ?_⟩
    intro i
    have e := t (.inr (-i))
    change covector h (.inr (-i)) ≠ 0 ↔ -i ∈ freqZeros V at e
    rw [ne_eq, cov_zero, in_freqZeros, neg_neg] at e
    exact e.trans Finset.mem_compl.symm
  rintro ⟨u,v⟩ (i | j)
  · exact u i
  change covector h (.inr j) ≠ 0 ↔ j ∈ freqZeros V
  rw [ne_eq, cov_zero, in_freqZeros]
  exact (v (-j)).trans Finset.mem_compl

end
end RF.CyclicRootRoles.At22.Literal
