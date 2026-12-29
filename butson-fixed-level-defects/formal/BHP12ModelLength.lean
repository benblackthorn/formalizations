module

public import BHP12ModelTests
public import Mathlib.SetTheory.Cardinal.Finite

public section

/- First fifteen powers, not a supplied period or orbit count. -/
noncomputable section

namespace Butson.DirectionLaw.Optimizer
local notation "Z" => (ZMod 5)
/-- Reverse an untwisted step using the inverse block permutation at the current clock site. -/
private def undo (π : Family 5) (z : Address) : Address :=
  let s := z.1
  let k := z.2.1
  let h := z.2.2.1
  let t := (π k).symm (z.2.2.2 + π k s)
  (t,k+h,h,π (k+h) t-π (k+h) s)

private theorem back (π : Family 5) (x : Address) : undo π (turn π x) = x := by
  obtain ⟨t,l,h,d⟩ := x
  rw [turn_rule]
  simp only [undo,sub_add_cancel,Equiv.symm_apply_apply,Equiv.apply_symm_apply,
    sub_sub_cancel]

private theorem inject (π : Family 5) (n : ℕ) : Function.Injective ((turn π)^[n]) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih =>
    intro x y h
    change (turn π)^[n] (turn π x) = (turn π)^[n] (turn π y) at h
    exact (back π x).symm.trans ((congrArg (undo π) (ih h)).trans (back π y))

private theorem clock (π : Family 5) (n : ℕ) (x : Address) :
    ((turn π)^[n] x).2.1 = x.2.1 - (n : Z)*x.2.2.1 := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    obtain ⟨t,l,h,d⟩ := x
    change ((turn π)^[n] (turn π (t,l,h,d))).2.1 = l - (n.succ : Z)*h
    rw [ih,turn_rule,Nat.cast_succ]
    change l-h-(n : Z)*h = l-((n : Z)+1)*h
    ring

private theorem no_small (r : Test) {n : ℕ} (hpos : 0<n) (hs : n<15) :
    (turn (model r))^[n] probe ≠ probe := by
  intro e
  have key : (4 : Z) - (n : Z)*4 = 4 :=
    (clock (model r) n probe).symm.trans (congrArg (fun p : Address => p.2.1) e)
  have small : ∀ m : Fin 15, 0<m.val → (4 : Z) - (m.val : Z)*4 = 4 →
      m.val = 5 ∨ m.val = 10 := by decide
  have h : n=5 ∨ n=10 := small ⟨n,hs⟩ hpos key
  rcases h with h | h
  · subst n
    apply no_ten r
    change (turn (model r))^[5] ((turn (model r))^[5] probe) = probe
    rw [e,e]
  · subst n
    exact no_ten r e

private theorem split_iter (f : Address → Address) (n m : ℕ) (z : Address) :
    f^[n+m] z = f^[n] (f^[m] z) := by
  induction m generalizing z with
  | zero => rfl
  | succ m ih => exact ih (f z)

private theorem apart (r : Test) (i j : Fin 15) (h : i.val<j.val) :
    (turn (model r))^[i.val] ≠ (turn (model r))^[j.val] := by
  intro e
  have small : j.val-i.val < 15 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt
  apply no_small r (Nat.sub_pos_of_lt h) small
  apply inject (model r) i.val
  rw [← split_iter,Nat.add_sub_of_le (Nat.le_of_lt h)]
  exact congrFun e.symm probe

theorem fifteen (r : Test) : 15 ≤ cyclic (model r) := by
  classical
  let f : Fin 15 → ↥(powers (model r)) :=
    fun i => ⟨(turn (model r))^[i.val],i.val,rfl⟩
  have hf : Function.Injective f := by
    intro i j e
    have h : (turn (model r))^[i.val] = (turn (model r))^[j.val] :=
      congrArg (fun t : ↥(powers (model r)) => t.val) e
    rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
    · exact False.elim (apart r i j lt h)
    · exact Fin.ext eq
    · exact False.elim (apart r j i gt h.symm)
  have e := Nat.card_le_card_of_injective f hf
  rw [Nat.card_fin] at e
  exact e

end Butson.DirectionLaw.Optimizer
