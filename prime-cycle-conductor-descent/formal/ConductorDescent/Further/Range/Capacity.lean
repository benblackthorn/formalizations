module

public import ConductorDescent.Interval.BlockCrossings
public import ConductorDescent.Interval.PackSize

/-!
# Reserving the base cycles

Every occurrence of one uses a different prime cycle. Among the
remaining cycles, each can take at most one selected product if the
products remain distinct after raising them to each prime exponent.
-/

public section

namespace ConductorDescent.Further.Range

open Boundary Interval.Time Finset
open scoped Classical

universe u

variable {k : ℕ} {G : Type u} {S : Finset G} {L : List ℕ}

/-- A product is charged unless it has nontrivial prime order. -/
@[expose]
def Charged (z : ℂ) : Prop :=
  ∀ m : ℕ, m.Prime → z ^ m = 1 → z = 1

private theorem reserve {X : Multiset ℂ} (cyc : Packing k X L)
    (ko : Odd k) (f : G → ℂ)
    (hit : ∀ x ∈ S, f x ∈ X)
    (no : ∀ x ∈ S, ∀ m : ℕ, m.Prime → f x ^ m ≠ 1)
    (inj : ∀ m : ℕ, m.Prime → Set.InjOn (fun x => f x ^ m) ↑S) :
    X.count 1 + S.card ≤ L.length := by
  induction cyc generalizing S with
  | nil =>
    have h : S = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by simpa using hit x hx
    simp [h]
  | @cons m a _ _ mp _ ha _ ih =>
    let P := fun x => f x ∈ cycleBag m a
    have tail := S.filter_subset (fun x => ¬ P x)
    have used := ih
      (S := S.filter fun x => ¬ P x)
      (fun x hx => (Multiset.mem_add.mp (hit x (tail hx))).resolve_left (mem_filter.mp hx).2)
      (fun x hx => no x (tail hx)) (fun l lp => (inj l lp).mono tail)
    have cap : (cycleBag m a).count 1 + (S.filter P).card ≤ 1 := by
      by_cases h : 1 ∈ cycleBag m a
      · have nd : (cycleBag m a).Nodup :=
          Multiset.Nodup.map (cycle_entry_injective mp (letter_ne_zero ko.pos.ne' ha))
            Finset.univ.nodup
        have empty : S.filter P = ∅ := by
          refine eq_empty_iff_forall_notMem.mpr ?_
          intro x hx
          obtain ⟨xs, mem⟩ := mem_filter.mp hx
          exact no x xs m mp ((cycle_power mp mem).trans
            ((cycle_power mp h).symm.trans (one_pow m)))
        rw [Multiset.nodup_iff_count_eq_one.mp nd _ h, empty, card_empty, add_zero]
      rw [Multiset.count_eq_zero.mpr h, zero_add]
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨xs, xm⟩ := mem_filter.mp hx
      obtain ⟨ys, ym⟩ := mem_filter.mp hy
      exact inj m mp xs ys ((cycle_power mp xm).trans (cycle_power mp ym).symm)
    have split := card_filter_add_card_filter_not (s := S) P
    rw [Multiset.count_add, List.length_cons]
    omega

/-- Each correction, each selected charged product and each unselected
one use different cycles. -/
theorem reserved_limit {X : Multiset ℂ} {e : ℕ} (cyc : Packing k X L)
    (ko : Odd k) (f : G → ℂ) (hit : ∀ x ∈ S, f x ∈ X) (chg : ∀ x ∈ S, Charged (f x))
    (ones : e + (S.filter fun x => f x = 1).card ≤ X.count 1)
    (inj : ∀ m : ℕ, m.Prime → Set.InjOn (fun x => f x ^ m) ↑S) :
    S.card + e ≤ L.length := by
  let P := fun x => f x = 1
  have tail := S.filter_subset (fun x => ¬ P x)
  have used := reserve cyc ko f
    (S := S.filter fun x => ¬ P x) (fun x hx => hit x (tail hx))
    (fun x hx m mp h => (mem_filter.mp hx).2 (chg x (tail hx) m mp h))
    (fun m mp => (inj m mp).mono tail)
  have split := card_filter_add_card_filter_not (s := S) P
  change e + (S.filter P).card ≤ _ at ones
  omega

end ConductorDescent.Further.Range
