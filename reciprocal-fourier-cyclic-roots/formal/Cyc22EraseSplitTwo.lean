module

public import Cyc22EraseSplitSign

public section

/- A kernel vector need not have the full witness support. All that
   is used is zero at each excluded labelled frequency. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Disjoint
open scoped BigOperators Classical
open Polynomial

variable {q : ℂ} {A V : Finset G} {x : G → ℂ}

theorem other_zero (empty : (paired Aᶜ).card = 0)
    (d : Bool) (j : Key) (hj : j ∈ layer Aᶜ d) : tag (!d) j ∈ A := by
  by_contra bad
  have alt := (in_layer Aᶜ (!d) j).mpr (Finset.mem_compl.mpr bad)
  have mem : j ∈ paired Aᶜ := by
    cases d
    · exact Finset.mem_inter.mpr ⟨hj,alt⟩
    · exact Finset.mem_inter.mpr ⟨alt,hj⟩
  have pos : 0 < (paired Aᶜ).card := Finset.card_pos.mpr ⟨j,mem⟩
  exact (Nat.ne_of_gt pos) empty

theorem isolate_bit (hq : IsPrimitiveRoot q 22) (x : G → ℂ) (b d : Bool) (j : Key) :
    fwd q x (tag d j) + (if b then -1 else 1) * fwd q x (tag (!d) j) =
      2 * ((-1 : ℂ)^(digit d * digit b) * shortWave q (component x b) j) := by
  rw [physical_split hq,physical_split hq]
  cases b <;> cases d <;> simp [digit] <;> ring

theorem two_phase (hq : IsPrimitiveRoot q 22) (hx : x ∈ K q A V)
    (empty : (paired Aᶜ).card = 0) (b : Bool) (i : Key)
    (one : ∀ t, t ≠ i → component x b t = 0)
    (d : Bool) (j : Key) (hj : j ∈ layer Aᶜ d) :
    fwd q x (tag d j) = 2 * (phase q (tag d j) (tag b i) * x (tag b i)) := by
  have e := isolate_bit hq x b d j
  rw [hx.2 _ (other_zero empty d j hj),mul_zero,add_zero] at e
  have s : shortWave q (component x b) j = ((q^12)^j.val)^i.val * x (tag b i) := by
    unfold shortWave
    refine Finset.sum_eq_single i ?_ ?_
    · intro t _ ne
      rw [one t ne,mul_zero]
    · simp
  rw [e,s,tag_phase hq]
  ring

theorem half_sum (hq : IsPrimitiveRoot q 22) (hx : x ∈ K q A V)
    (empty : (paired Aᶜ).card = 0) (b : Bool) (i l : Key)
    (one : ∀ t, t ≠ i → component x b t = 0) (d : Bool) :
    (∑ j : Key, phase q (-(tag (!b) l)) (tag d j) * fwd q x (tag d j)) =
    (if d then -1 else 1) * (∑ j ∈ layer Aᶜ d, aeval (q^12) (term i l j)) *
      (2 * x (tag b i)) := by
  let row (j : Key) := phase q (-(tag (!b) l)) (tag d j) * fwd q x (tag d j)
  have off (j : Key) (hj : j ∉ layer Aᶜ d) : row j = 0 := by
    have mem : tag d j ∈ A := by
      by_contra out
      exact hj ((in_layer Aᶜ d j).mpr (Finset.mem_compl.mpr out))
    unfold row
    rw [hx.2 _ mem,mul_zero]
  have trunc : (∑ j ∈ layer Aᶜ d, row j) = ∑ j : Key, row j :=
    Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => off j hj)
  change (∑ j : Key, row j) = _
  rw [← trunc,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  unfold row
  rw [two_phase hq hx empty b i one d j hj,← transfer hq b d i l j]
  ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Disjoint
end
