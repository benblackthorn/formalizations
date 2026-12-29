module

public import Cyc22EraseSupportTest

public section

/- This is the ONE-SIDED REDUCTION only. The upper bound is not
   assumed for a masked dual coordinate, but for the same primal
   graph and all nonzero inputs, and is applied a second time to U. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support
open scoped BigOperators Classical

variable {q : ℂ} {k : ↥(roster q)} {h w : G → ℂ}

/-- Exchange of the time and frequency copy of each index. -/
@[expose] def flip : Label → Label
  | .inl i => .inr i
  | .inr i => .inl i

theorem flip_twice (e : Label) : flip (flip e) = e := by
  cases e <;> rfl

theorem transposed (q : ℂ) (u : G → ℂ) (i : G) : dual q u i = fwd q u i := by
  rw [dual,fwd]
  apply Finset.sum_congr rfl
  intro j _
  simp only [phase,coeff,Nat.mul_comm]

theorem flip_zero (q : ℂ) (u : G → ℂ) (e : Label) :
    primal q u e = 0 ↔ opposite q u (flip e) = 0 := by
  rcases e with i | j
  · rfl
  · simp only [primal,flip,opposite,transposed,neg_eq_zero]

theorem flip_time (q : ℂ) (u : G → ℂ) :
    timeZeros (primal q u) = frequencyZeros (opposite q u) := by
  rfl

theorem flip_frequency (q : ℂ) (u : G → ℂ) :
    frequencyZeros (primal q u) = timeZeros (opposite q u) := by
  apply Finset.ext
  intro i
  simp only [timeZeros,frequencyZeros,Finset.mem_filter,Finset.mem_univ,true_and]
  exact flip_zero q u (.inr i)

theorem turn {u : G → ℂ} (h : Law (opposite q) u) : Law (primal q) u := by
  constructor
  · rw [flip_time,flip_frequency]
    exact h.1.symm
  · intro e he v rest
    apply (flip_zero q v e).mpr
    apply h.2 (flip e) ((flip_zero q u e).mp he) v
    intro f hf ne
    have hz : primal q u (flip f) = 0 := by
      rw [flip_zero,flip_twice]
      exact hf
    have hf' : flip f ≠ e := by
      intro eq
      apply ne
      rw [← eq,flip_twice]
    have last := (flip_zero q v (flip f)).mp (rest _ hz hf')
    rw [flip_twice] at last
    exact last

theorem halves (J K : Finset G) (small : J.card ≤ 11) (other : K.card ≤ 11)
    (covers : ∀ i, i ∉ J → i ∈ K) : J.card = 11 ∧ K.card = 11 ∧ K = Jᶜ := by
  have sub : Jᶜ ⊆ K := fun i hi => covers i (Finset.mem_compl.mp hi)
  have le := Finset.card_le_card sub
  have n : Fintype.card G = 22 := ZMod.card 22
  have size : (Jᶜ).card = 22 - J.card := by rw [Finset.card_compl,n]
  have lower : 11 ≤ (Jᶜ).card := by rw [size]; exact Nat.sub_le_sub_left small 22
  have eq : (Jᶜ).card = 11 := Nat.le_antisymm (le.trans other) lower
  have sum : 11 + J.card = 22 :=
    calc
      11 + J.card = (Jᶜ).card + J.card := by rw [eq]
      _ = 22 := by rw [size]; exact Nat.sub_add_cancel (small.trans (by decide : 11 ≤ 22))
  have cj : J.card = 11 := Nat.add_left_cancel (show 11 + J.card = 11 + 11 from sum)
  exact ⟨cj,Nat.le_antisymm other (lower.trans le),
    (Finset.eq_of_subset_of_card_le sub (other.trans lower)).symm⟩

theorem half_if {c : Choice q k h w} (p : special c →ₐ[ℂ] ℂ)
    (hr : p (specialize (base c) (radial c)) = 0)
    (cut : ∀ t : G → ℂ, t ≠ 0 → Law (primal q) t → (timeZeros (primal q t)).card ≤ 11) :
    (timeZeros (primal q (primalAt p))).card = 11 ∧
    (frequencyZeros (primal q (primalAt p))).card = 11 ∧
    timeZeros (opposite q (dualAt p)) = (timeZeros (primal q (primalAt p)))ᶜ ∧
    frequencyZeros (opposite q (dualAt p)) = (frequencyZeros (primal q (primalAt p)))ᶜ := by
  obtain ⟨hp,hd,dis,nx,nd,_⟩ := boundary p hr
  have xnz : primalAt p ≠ 0 := by
    intro z
    exact nx (congrFun z c.L)
  have unz : dualAt p ≠ 0 := by
    intro z
    apply nd
    rw [z]
    simp [opposite,dual]
  have t := cut (primalAt p) xnz hp
  have f := cut (dualAt p) unz (turn hd)
  rw [flip_time] at f
  have lift (e : Label) (ne : primal q (primalAt p) e ≠ 0) :
      opposite q (dualAt p) e = 0 := (mul_eq_zero.mp (dis e)).resolve_left ne
  have a := halves (timeZeros (primal q (primalAt p)))
    (timeZeros (opposite q (dualAt p))) t (by rw [hd.1]; exact f) (by
      intro i hi
      simp only [timeZeros,Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
      exact lift (.inl i) hi)
  have b := halves (frequencyZeros (primal q (primalAt p)))
    (frequencyZeros (opposite q (dualAt p))) (by rw [← hp.1]; exact t) f (by
      intro i hi
      simp only [frequencyZeros,Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
      exact lift (.inr i) hi)
  exact ⟨a.1,b.1,a.2.2,b.2.2⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support
end
