module

public import Cyc22EraseLiveSlope

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
open scoped BigOperators Classical

/-- Low moments and boundary coefficient relation between two functions. -/
structure Tilt (n : ℕ) (σ : Key) (a b : Key → Key) : Prop where
  low : Low (n+1) b
  edge : ∀ j : ℕ, j+n = 10 → ∃ c : Key, c * (n : Key) = σ ∧
    mu b j = c * mu a (j+1)

theorem edge_diff {u : Key → Key} {n j : ℕ} (lo : Low (n+1) u) (bd : j+n = 10) :
    mu (diff u) (j+1) = ((n : Key)) * mu u j := by
  have drop : (∑ i ∈ Finset.range j, mu u i * (-1)^(j+1-i) *
      ((j+1).choose i : Key)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have sm := Finset.mem_range.mp hi
    have bound : i+(n+1) < 11 := by
      exact (Nat.add_lt_add_right sm (n+1)).trans_le
        (show j+(n+1) ≤ 11 by rw [← Nat.add_assoc,bd])
    rw [lo i bound,zero_mul,zero_mul]
  have residue : -(((j+1 : ℕ) : Key)) = (n : Key) := by
    calc
      _ = (n : Key) - (((j+1 : ℕ) : Key) + (n : Key)) := by ring
      _ = _ := by
        rw [← Nat.cast_add, show j+1+n = 11 by rw [Nat.add_right_comm,bd],
          show ((11 : ℕ) : Key) = 0 by decide,sub_zero]
  rw [digit,drop,zero_sub,← neg_mul,residue]

theorem tilt_mu (a b : Key → Key) (i : Key) (j : ℕ) :
    mu (fun x => diff b x - i * a x) j = mu (diff b) j - i * mu a j := by
  simp only [mu,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]

theorem develop {a b : Key → Key} {i σ : Key} {n : ℕ}
    (lo : Low (n+1) a) (prior : Tilt n σ (diff a) (fun x => diff b x - i * a x)) :
    Tilt (n+1) (i+σ) a b := by
  have lift : Low (n+1+1) b := by
    apply integrate
    intro j hj
    have e := prior.low j hj
    rw [tilt_mu,lo j hj,mul_zero,sub_zero] at e
    exact e
  refine ⟨lift,?_⟩
  intro j hj
  have next : j+1+n = 10 := by rwa [Nat.add_right_comm, Nat.add_assoc]
  obtain ⟨k,ks,ke⟩ := prior.edge (j+1) next
  rw [tilt_mu,edge_diff lift hj,
    edge_diff lo next] at ke
  have ne : ((n+1 : ℕ) : Key) ≠ 0 := by
    intro zero
    have eqn := congrArg (fun t : ZMod 11 => t.val) zero
    change (((n+1 : ℕ) : ZMod 11).val) = (0 : ZMod 11).val at eqn
    have small : n+1 < 11 :=
      Nat.lt_succ_of_le ((Nat.le_add_left _ j).trans hj.le)
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt small, ZMod.val_zero] at eqn
    exact Nat.succ_ne_zero n eqn
  have divide : ∀ d u : Key, d ≠ 0 → ∃ c : Key, c*d = u := by decide
  obtain ⟨c,hc⟩ := divide _ (i+σ) ne
  refine ⟨c,hc,?_⟩
  apply sub_eq_zero.mp
  apply cancel _ _ ne
  calc
    _ = (((n+1 : ℕ) : Key) * mu b j - i * mu a (j+1)) -
          σ * mu a (j+1) + ((i+σ)-c*((n+1 : ℕ) : Key))*mu a (j+1) := by ring
    _ = 0 := by rw [ke,hc,sub_self,zero_mul,add_zero,← mul_assoc,ks,sub_self]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
end
