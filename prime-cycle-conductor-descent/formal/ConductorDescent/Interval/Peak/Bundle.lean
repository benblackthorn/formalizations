module

public import ConductorDescent.Interval.Peak.OddEight

/-!
# One source against an entire parity class
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

open Boundary

namespace Balanced

variable {a b : Fin 3 → ℤ} {x y z u v w k d : ℤ}

/-- All occurrences of one signed distance have the same source.
When the targets are even, the source is a full block. -/
@[expose] def Bundle (a : Fin 3 → ℤ) (k : ℤ) :=
  ∃ (d : ℤ) (i : Idx), (d = 3*k ∨ d = -(3*k)) ∧
    ((∀ j l, gap a j l = d ↔ j = i ∧ Odd (l.elim 0 a)) ∨
      (i ≠ none ∧ ∀ j l, gap a j l = d ↔ j = i ∧ ¬Odd (l.elim 0 a)))

private theorem Bundle.neg (h : Bundle b k) : Bundle (-b) k := by
  obtain ⟨d,i,e,h⟩ := h
  have same (j : Idx) : j.elim 0 (-b) = -j.elim 0 b := by cases j <;> simp
  have eq (j l : Idx) : gap (-b) j l = -d ↔ gap b j l = d := by
    rw [gap,same,same,neg_sub_neg,← neg_sub,neg_inj,gap]
  refine ⟨-d,i,by omega,?_⟩
  simpa only [eq,same,odd_neg] using h

private theorem Bundle.perm (h : Bundle b k) (σ : Equiv.Perm (Fin 3)) :
    Bundle (b ∘ σ) k := by
  obtain ⟨d,i,e,h⟩ := h
  let f := Equiv.optionCongr σ
  have same (j : Idx) : j.elim 0 (b ∘ σ) = (f j).elim 0 b := by cases j <;> rfl
  have eq (j : Idx) : j = f.symm i ↔ f j = i := by rw [Equiv.eq_symm_apply]
  refine ⟨d,f.symm i,e,?_⟩
  rcases h with odd|⟨ne,even⟩
  · left
    intro j l
    rw [gap,same,same,eq]
    exact odd _ _
  right
  refine ⟨fun u => ne ((congrArg f u).symm.trans (f.apply_symm_apply _)).symm,?_⟩
  intro j l
  rw [gap,same,same,eq]
  exact even _ _

theorem Bundle.transfer (h : Bundle b k) (m : MatchesTriple a b) : Bundle a k := by
  rcases m with ⟨σ,rfl|rfl⟩
  · exact h.perm σ
  exact (h.perm σ).neg

theorem rev_card (a : Fin 3 → ℤ) (d : ℤ) :
    (edges a (-d)).card = (edges a d).card := by
  rw [edges,edges,card_filter,card_filter]
  have eq (j l : Idx) : gap a j l = -d ↔ gap a l j = d := by
    rw [gap,gap]
    omega
  simp only [eq]
  exact Equiv.sum_comp (Equiv.prodComm Idx Idx)
    (fun i => if gap a i.1 i.2 = d then 1 else 0)

theorem one_edge (f : Normal a x (x+2*k) (2*k)) (pos : 0 < k) (e : k = |x|)
    (sign : d = 3*k ∨ d = -(3*k)) : (edges a d).card = 1 := by
  suffices (edges a (3*k)).card = 1 by
    rcases sign with rfl|rfl
    · exact this
    rwa [rev_card]
  rw [f.count (by omega),single pos e]
  simp [ev,show 2*k ≠ 3*k by omega]

end Balanced

end ConductorDescent.Interval.Peak
