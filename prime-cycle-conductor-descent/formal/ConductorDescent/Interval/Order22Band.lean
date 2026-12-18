module

public import ConductorDescent.Interval.StrictLag
public import ConductorDescent.Interval.TimeBands

/-!
# The fixed projected cycle at order twenty-two

All lags use the same thirteen possible labels, apart from four
singleton products per lag. A projected outside cycle thus uses
at least seven of those labels. Two such cycles must meet, and
cycles of different lengths would meet at least twice.
-/

public section

namespace ConductorDescent.Interval.Order22

universe u v

open Boundary Finset Time Strict
open scoped Classical

variable {k q r : ℕ} {X : Multiset ℂ} {D T U : Finset ℂ} {a : ℂ}

/-- A complete outside cycle with at most four labels outside D. -/
structure Near (D : Finset ℂ) (q : ℕ) (T : Finset ℂ) : Prop where
  prime : q.Prime
  large : 11 ≤ q
  band : Band T q T
  close : q ≤ (D ∩ T).card + 4

theorem near (hk : k ≠ 0) (least : 7 = k.minFac) (qp : q.Prime) (qd : q ∣ k)
    (ne : q ≠ 7) (ha : a ∈ roots k) (sub : cycleBag q a ≤ X)
    (cover : X.card ≤ mass 7 D X + 4) : Near D q (powerImage 7 (cycleBag q a)) := by
  have cop := (Nat.coprime_primes qp (by decide)).mpr ne
  refine ⟨qp, (next least qp qd).resolve_left ne,
    Time.band hk qp cop ha (le_refl _) (fun z hz =>
      Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ hz)), ?_⟩
  obtain ⟨Y, rfl⟩ := exists_add_of_le sub
  rw [Multiset.card_add, card_cycleBag, mass_add] at cover
  let T := powerImage 7 (cycleBag q a)
  have eq : mass 7 (D ∩ T) (cycleBag q a) = mass 7 D (cycleBag q a) := by
    apply sum_subset inter_subset_left
    intro z hz out
    exact Multiset.count_eq_zero.mpr fun hit => out
      (mem_inter.mpr ⟨hz, Multiset.mem_toFinset.mpr hit⟩)
  have bound := mass_cycle hk ha qp qd (qp.coprime_iff_not_dvd.mp cop) (D ∩ T)
  rw [eq] at bound
  have := mass_le 7 D Y
  exact le_trans (by omega : q ≤ mass 7 D (cycleBag q a) + 4) (Nat.add_le_add_right bound _)

theorem Near.unique (left : Near D q T) (right : Near D r U) (size : D.card ≤ 13) :
    q = r ∧ T = U := by
  have bound := card_le_card
    (union_subset (inter_subset_left (s₁ := D) (s₂ := T))
      (inter_subset_left (s₁ := D) (s₂ := U)))
  have inter : (D ∩ T) ∩ (D ∩ U) ⊆ T ∩ U :=
    inter_subset_inter inter_subset_right inter_subset_right
  have count := card_union_add_card_inter (D ∩ T) (D ∩ U)
  have := card_le_card inter
  have := left.close
  have := right.close
  have := left.large
  have := right.large
  have l : Band (T ∪ U) q T := ⟨subset_union_left, left.band.2⟩
  have h : Band (T ∪ U) r U := ⟨subset_union_right, right.band.2⟩
  have same : q = r := by
    by_contra diff
    have := l.meet h left.prime right.prime diff
    omega
  subst r
  exact ⟨rfl, l.same h (card_pos.mp (by omega)).ne_empty⟩

end ConductorDescent.Interval.Order22
