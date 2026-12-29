module

public import RFT21CapSplitInterface

public section

/- Loop and coloop blocks vanish only with a nonempty remainder.
   The one-label calculation is separate. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Cap

variable {ι : Type} [DecidableEq ι] (N : ℕ) {ρ : Finset ι → ℕ}

private theorem dead {A S : Finset ι} (hz : raw N ρ A S = 0)
    (cap : uniform ρ A S → bound S.card (dim ρ A S) = 0) : conclusion N ρ A S := by
  have z : signed N ρ A S = 0 := by rw [signed,hz,mul_zero]
  unfold conclusion
  rw [z]
  exact ⟨le_rfl,bound_nonneg _ _,fun u => (cap u).symm⟩

theorem zero_dim (h : Marginal ρ) (A S : Finset ι) (hs : S.Nonempty)
    (hz : dim ρ A S = 0) : conclusion N ρ A S :=
  dead N (raw_zero N h A S hs hz) (fun _ => by simp [hz,bound])

theorem loop (h : Marginal ρ) (A S : Finset ι) (e : ι) (he : e ∉ S)
    (hs : S.Nonempty) (bot : ρ (insert e A) = ρ A) :
    conclusion N ρ A (insert e S) := by
  have z := raw_flat N ρ A S e he hs 0
    (fun J _ => h.closed (grow A J) bot)
  refine dead N z ?_
  intro u
  have step := u (insert e ∅) (Finset.insert_subset_insert e (Finset.empty_subset S))
  rw [add_right,Finset.union_empty] at step
  have card : (insert e (∅ : Finset ι)).card = 1 := by simp
  have d : dim ρ A (insert e S) = 0 := by
    by_contra nz
    have one_le : 1 ≤ dim ρ A (insert e S) := Nat.pos_of_ne_zero nz
    rw [bot, card, min_eq_right one_le] at step
    exact (ne_of_lt (Nat.lt_succ_self (ρ A))) step
  simp [d,bound]

theorem coloop (h : Marginal ρ) (A S : Finset ι) (e : ι) (he : e ∉ S)
    (hs : S.Nonempty) (top : ρ (insert e (A ∪ S)) ≠ ρ (A ∪ S)) :
    conclusion N ρ A (insert e S) := by
  have z : raw N ρ A (insert e S) = 0 := by
    refine raw_flat N ρ A S e he hs 1 ?_
    intro J hJ
    exact unit_of_ne h e _ (fun hz => top (h.closed (grow_right A hJ) hz))
  refine dead N z ?_
  intro u
  have step := u S (Finset.subset_insert e S)
  have rise := unit_of_ne h e (A ∪ S) top
  let k := ρ (A ∪ S) - ρ A
  have riseDim : dim ρ A (insert e S) = k + 1 := by
    unfold dim
    rw [add_right,rise]
    calc
      (ρ (A ∪ S) + 1) - ρ A = (1 + ρ (A ∪ S)) - ρ A :=
        congrArg (fun n : ℕ => n - ρ A) (Nat.add_comm _ _)
      _ = 1 + k := Nat.add_sub_assoc (h.mono (grow A S)) 1
      _ = k + 1 := Nat.add_comm _ _
  rw [riseDim] at step
  have hk : k = min (k+1) S.card := by
    have read := congrArg (fun n : ℕ => n - ρ A) step
    simpa only [k, Nat.add_sub_cancel_left] using read
  have same : k = S.card := by
    by_contra ne
    have lt : k < S.card := lt_of_le_of_ne (dim_le h A S) ne
    rw [min_eq_left (Nat.succ_le_of_lt lt)] at hk
    exact (ne_of_lt (Nat.lt_succ_self k)) hk
  have count : dim ρ A (insert e S) = S.card + 1 := by rw [riseDim,same]
  rw [Finset.card_insert_of_notMem he,count]
  exact bound_full (Finset.card_pos.mpr hs)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Cap
end
