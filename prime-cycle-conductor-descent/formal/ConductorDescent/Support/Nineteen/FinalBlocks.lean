module

public import ConductorDescent.Support.Nineteen.TwoMixed
import ConductorDescent.Support.Nineteen.MixedBlocks
import ConductorDescent.Further.Range.Extraction

/-!
# Marking a cycle and comparing its own projected phase
-/

public section

namespace ConductorDescent.Statements

open Order19 Boundary

namespace Order19

open Finset
open Interval.Nineteen (Pair)

variable {k q s : ℕ} {A B : Row} {R : Lags} {a b : ℂ}

theorem mixed_blocks (pair : Pair k A B)
    (qp : q.Prime) (sp : s.Prime) (ha : a ∈ roots k) (hb : b ∈ roots k)
    {X Y : Multiset ℂ} (h : X + Y ≤ rowBag A)
    (l : X ≤ cycleBag q a) (r : Y ≤ cycleBag s b) (sx : 0 < X.card) (sy : 0 < Y.card) :
    ∃ S T, Disjoint S T ∧ CycleBlock A q S ∧ CycleBlock A s T ∧
      S.card = X.card ∧ T.card = Y.card ∧ S.val.map A = X ∧ T.val.map A = Y := by
  obtain ⟨S,T,d,rfl,rfl⟩ := Further.Range.realize_two A h
  simp only [Multiset.card_map,card_val] at sx sy ⊢
  exact ⟨S,T,d,⟨card_pos.mp sx,Further.Range.block_part qp (letter_ne_zero pair.hk ha) l⟩,
    ⟨card_pos.mp sy,Further.Range.block_part sp (letter_ne_zero pair.hk hb) r⟩,
    rfl,rfl,rfl,rfl⟩

theorem same_phase (pair : Pair k A B) (lags : InverseLags k A B R)
    (m : Mixed k q s A) (n : Mixed k q s B) (hb : b ∈ roots k)
    (eq : rowBag (completedRow A) = cycleBag q a + cycleBag s b ∨
      rowBag A = {1} + (cycleBag q a + cycleBag s b)) :
    deletePrimary k s b = 1 := by
  obtain ⟨P⟩ := m.divide pair
  obtain ⟨_,_,dq,ds,_⟩ := P.form.form
  have col :=
    (mixed_collapse pair.odd.pos P.form.left P.form.right P.ne dq ds hb eq).2
  obtain ⟨_,⟨η,_,ha,_,_,same,_⟩,_⟩ :=
    (two_mixed_capacities_at_nineteen k pair.odd pair.least A B pair.mem q s q s
      m n R lags).2 rfl
  have signs : rowSum A = rowSum B := by
    have a := (m.data pair).1
    have b := (n.data pair.swap).1
    rcases a with ⟨rfl,rfl,a⟩ | ⟨rfl,rfl,a⟩ | ⟨rfl,rfl,a⟩ <;>
      rcases b with ⟨_,_,b⟩ | ⟨_,_,b⟩ | ⟨_,_,b⟩ <;> first | exact a.trans b.symm | omega
  have e := add_left_cancel (col.2.symm.trans ha.2)
  exact (mul_left_cancel₀ (Nat.cast_ne_zero.mpr P.form.right.ne_zero : (s : ℂ) ≠ 0) e).trans
    (same signs).1

end Order19

end ConductorDescent.Statements
