/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Bareiss.Returns
import HadamardCount.Listing.Bareiss.Condensation

/-!
# One step of Gauss-Jordan elimination

`step_run`: one step `gaussJordanStep r k u` with a positive pivot copies the pivot row, writes
zero in the rest of the pivot column, and replaces every other entry by the exact quotient of
the condensation identity. Suppose that the previous divisor is nonzero and the target
table agrees on the pivot row and satisfies the condensation identity on every other
row. If its entries fit their words, the step returns that table and uses the pivot as
the next divisor. It fills every cell of the grid and charges every addressed read.
-/

public section


namespace HadamardCount.Listing.Bareiss.GaussJordan
open Elimination

theorem step_run {m b r k : ℕ} (u : Grid m b × Word b) (hr : r≤m) (hk : k<r)
    (old nxt : ℕ → ℕ → ℤ) (rep : Represents u.1 r (r+m) old)
    (hp : 0<old k k) (hd : u.2.val≠0)
    (copy : ∀ j<r+m, nxt k j = old k j)
    (update : ∀ i<r, i≠k → ∀ j<r+m,
      old k k * old i j - old i k * old k j = u.2.val * nxt i j)
    (width : ∀ i<r, ∀ j<r+m, (nxt i j).natAbs≤2^b) :
    ∃ v, Returns (gaussJordanStep r k u) v ∧ Represents v.1 r (r+m) nxt ∧ v.2.val=old k k := by
  have hkc : k<r+m := by omega
  obtain ⟨p,pr,pe⟩ := rep.2.2 k hk k hkc
  have pos : 0<p.val := pe ▸ hp
  have cells (i : ℕ) (hi : i<r) (j : ℕ) (hj : j<r+m) :
      ∃ x, Returns (gaussJordanCell p u k i j) x ∧ x.val=nxt i j := by
    let tag := (decide (i=k),decide (j=k))
    have rt : Returns (instr 3 (fun _ => some (decide (i=k),decide (j=k)))) tag :=
      Returns.instr _ _ _ rfl
    by_cases hik : i=k
    · subst i
      obtain ⟨x,rx,ex⟩ := rep.2.2 k hk j hj
      refine ⟨x,?_,ex.trans (copy j hj).symm⟩
      unfold gaussJordanCell
      apply Returns.bind rt
      simpa [tag] using rx
    · by_cases hjk : j=k
      · subst j
        have id := update i hi hik k hkc
        have hz : nxt i k = 0 := by
          apply (mul_eq_zero.mp (show u.2.val*nxt i k=0 by rw [← id]; ring)).resolve_left hd
        refine ⟨Word.zero b,?_,hz.symm⟩
        unfold gaussJordanCell
        apply Returns.bind rt
        simpa [tag,hik] using Returns.pure (Word.zero b)
      · obtain ⟨x,rx,ex⟩ := rep.2.2 i hi j hj
        obtain ⟨a,ra,ea⟩ := rep.2.2 i hi k hkc
        obtain ⟨c,rc,ec⟩ := rep.2.2 k hk j hj
        have hnew := width i hi j hj
        have id : p.val*x.val-a.val*c.val=u.2.val*nxt i j := by
          rw [pe,ex,ea,ec]; exact update i hi hik j hj
        refine ⟨⟨nxt i j,hnew⟩,?_,rfl⟩
        unfold gaussJordanCell
        apply Returns.bind rt
        simp only [tag,decide_eq_false hik,decide_eq_false hjk,Bool.false_eq_true,ite_false]
        apply Returns.bind rx
        apply Returns.bind ra
        apply Returns.bind rc
        exact ⟨12, quotient_of_identity _ _ _ _ _ _ hd id hnew⟩
  obtain ⟨T,hT,repT⟩ := grid_preserves r (r+m) nxt (gaussJordanCell p u k) hr (by omega) cells
  refine ⟨(T,p),?_,repT,pe⟩
  unfold gaussJordanStep
  apply Returns.bind pr
  apply Returns.bind (Returns.check _ pos)
  exact Returns.bind hT (Returns.pure _)

end HadamardCount.Listing.Bareiss.GaussJordan
