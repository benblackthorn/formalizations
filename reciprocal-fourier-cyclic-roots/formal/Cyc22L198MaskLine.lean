module

import Cyc22LiveMove
public import Cyc22L198DegreeInterface
public import Cyc22EraseFlagsKernel
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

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

/- Ordered mask involution. The omitted (physical) columns must
   be reversed, not just complemented. -/
/-- Address keeping the first mask and taking frequency zeros on the second. -/
@[expose] def address (p : Mask) : Mask := (p.1, freqZeros p.2)

theorem reverse_address (p : Mask) : address (address p) = p := by
  apply Prod.ext
  · rfl
  apply Finset.ext
  intro j
  change j ∈ freqZeros (freqZeros p.2) ↔ j ∈ p.2
  simp only [in_freqZeros, neg_neg, not_not]

theorem reflected_size (V : Finset G) : (freqZeros V).card + V.card = 22 := by
  have v := Fintype.card_congr (reflectedComplement V)
  rw [Fintype.card_coe, Fintype.card_coe] at v
  rw [v, Finset.card_compl_add_card]
  exact ZMod.card 22

theorem live_address (p : Mask) :
    p ∈ roster zeta ↔ Live zeta p.1 p.2 := by
  simp [roster]

theorem swapped (I V : Finset G) :
    (subFourier zeta V I).rank = (subFourier zeta I V).rank := by
  have e : subFourier zeta V I = Matrix.transpose (subFourier zeta I V) := by
    ext i j
    change zeta ^ (i.val.val*j.val.val) = zeta ^ (j.val.val*i.val.val)
    rw [mul_comm]
  rw [e, Matrix.rank_transpose]

theorem size_when_both (bal : I.card = (freqZeros V).card)
    (right : dim zeta I V = 1) (left : dim zeta V I = 1) :
    I.card = 11 ∧ V.card = 11 ∧ (subFourier zeta I V).rank = 10 := by
  have a := read_rank zeta I V
  have b := read_rank zeta V I
  rw [right] at a
  rw [left, swapped] at b
  have total := reflected_size V
  omega

theorem both_when_size (ci : I.card = 11) (cv : V.card = 11)
    (rank : (subFourier zeta I V).rank = 10) :
    dim zeta I V = 1 ∧ dim zeta V I = 1 := by
  have a := read_rank zeta I V
  have b := read_rank zeta V I
  rw [rank,cv] at a
  rw [swapped,rank,ci] at b
  omega

theorem kernel_line (hw : w ∈ K zeta I V) (nw : w ≠ 0) :
    dim zeta I V = 1 ↔ ∀ y ∈ K zeta I V, ∃ a : ℂ, y = a • w := by
  let L := Submodule.span ℂ ({w} : Set Vec)
  have first : L ≤ K zeta I V := by
    apply Submodule.span_le.mpr
    intro y hy
    have ey : y = w := hy
    rw [ey]
    exact hw
  have unit : Module.finrank ℂ L = 1 := finrank_span_singleton (K := ℂ) nw
  constructor
  · intro hdim y hy
    have eq : L = K zeta I V :=
      Submodule.eq_of_le_of_finrank_le first (le_of_eq (hdim.trans unit.symm))
    have inside : y ∈ L := eq.symm ▸ hy
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp inside
    exact ⟨a,ha.symm⟩
  intro line
  have eq : K zeta I V = L := by
    apply le_antisymm _ first
    intro y hy
    obtain ⟨a,ha⟩ := line y hy
    exact Submodule.mem_span_singleton.mpr ⟨a,ha.symm⟩
  change Module.finrank ℂ (K zeta I V) = 1
  rw [eq]; exact unit

theorem supported_nonzero {S : Finset G} (n : S.card = 11)
    (ok : ExactSupport w S) : w ≠ 0 := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < S.card by rw [n]; decide)
  exact fun e => (ok i).mpr hi (congrFun e i)

end
end RF.CyclicRootRoles.At22.Literal
