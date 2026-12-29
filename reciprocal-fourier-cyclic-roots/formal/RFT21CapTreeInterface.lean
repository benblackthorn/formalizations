module

public import RFT21CapDeadInterface
import Mathlib.Data.Finset.Empty
import Mathlib.Tactic.Ring

public section

/- Opposite child signs in raw become a sum in signed, also when
   the contracted dimension is zero. The Pascal bound uses that same
   recursion and no positivity hypothesis. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Cap

open scoped BigOperators Classical

variable {ι : Type} [DecidableEq ι] (N : ℕ) {ρ : Finset ι → ℕ}

theorem live (h : Marginal ρ) (A S : Finset ι) (e : ι) (he : e ∉ S)
    (base : ρ (insert e A) = ρ A + 1)
    (top : ρ (insert e (A ∪ S)) = ρ (A ∪ S))
    (left : conclusion N ρ A S) (right : conclusion N ρ (insert e A) S) :
    conclusion N ρ A (insert e S) := by
  have dl : dim ρ A S = dim ρ A (insert e S) := by
    unfold dim
    rw [add_right,top]
  have dr : dim ρ (insert e A) S = dim ρ A (insert e S) - 1 := by
    unfold dim
    rw [add_left,add_right,base]
    exact (Nat.sub_sub _ _ _).symm
  have pos : 0 < dim ρ A (insert e S) := by
    have d := h.mono (Finset.insert_subset_insert e (grow A S))
    rw [base] at d
    rw [dim,add_right]
    exact Nat.sub_pos_of_lt (Nat.lt_of_succ_le d)
  have small : dim ρ A (insert e S) ≤ S.card := by
    rw [← dl]
    exact dim_le h A S
  have plus : signed N ρ A (insert e S) =
      signed N ρ A S + signed N ρ (insert e A) S := by
    unfold signed
    rw [raw_split N ρ A S e he,dl,dr,
      Nat.sub_add_cancel (show 1 ≤ dim ρ A (insert e S) from pos),pow_succ]
    ring
  have caps : bound (insert e S).card (dim ρ A (insert e S)) =
      bound S.card (dim ρ A S) + bound S.card (dim ρ (insert e A) S) := by
    rw [Finset.card_insert_of_notMem he,dl,dr]
    exact pascal pos small
  rcases left with ⟨a,b,c⟩
  rcases right with ⟨d,f,g⟩
  unfold conclusion
  rw [plus,caps]
  refine ⟨add_nonneg a d,add_le_add b f,?_⟩
  intro u
  have ul : uniform ρ A S := by
    intro J hJ
    rw [dl]
    exact u J (fun _ hj => Finset.mem_insert.mpr (Or.inr (hJ hj)))
  have ur : uniform ρ (insert e A) S := by
    intro J hJ
    have z := u (insert e J) (Finset.insert_subset_insert e hJ)
    have ne : e ∉ J := fun hmem => he (hJ hmem)
    rw [add_right,Finset.card_insert_of_notMem ne] at z
    rw [add_left,base,dr]
    have move (a b : ℕ) : min (a+1) (b+1) = min a b + 1 := by
      by_cases h : a ≤ b
      · rw [min_eq_left (Nat.add_le_add_right h 1), min_eq_left h]
      · have h' : b ≤ a := (lt_of_not_ge h).le
        rw [min_eq_right (Nat.add_le_add_right h' 1), min_eq_right h']
    have back : dim ρ A (insert e S) - 1 + 1 = dim ρ A (insert e S) :=
      Nat.sub_add_cancel (show 1 ≤ dim ρ A (insert e S) from pos)
    have shift : min (dim ρ A (insert e S)) (J.card+1) =
        min (dim ρ A (insert e S)-1) J.card + 1 :=
      (congrArg (fun n : ℕ => min n (J.card+1)) back.symm).trans (move _ _)
    rw [shift] at z
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using z
  rw [c ul,g ur]

theorem interval (h : Marginal ρ) (S : Finset ι) :
    ∀ A : Finset ι, S.Nonempty → conclusion N ρ A S := by
  induction S using Finset.induction_on with
  | empty =>
    intro A hs
    obtain ⟨i,hi⟩ := hs
    simp at hi
  | @insert e S he ih =>
    intro A hs
    by_cases z : S = ∅
    · subst S
      exact singleton N h A e
    have nonempty := Finset.ne_empty_iff_nonempty.mp z
    by_cases zero : dim ρ A (insert e S) = 0
    · exact zero_dim N h A _ hs zero
    by_cases bot : ρ (insert e A) = ρ A
    · exact loop N h A S e he nonempty bot
    by_cases top : ρ (insert e (A ∪ S)) = ρ (A ∪ S)
    · exact live N h A S e he (unit_of_ne h e A bot) top
        (ih A nonempty) (ih (insert e A) nonempty)
    · exact coloop N h A S e he nonempty top

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Cap
end
