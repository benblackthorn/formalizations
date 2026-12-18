module

public import ConductorDescent.SmallNorm.Labels
public import ConductorDescent.SmallNorm.PowerPartition
public import ConductorDescent.Statements.PowerCounts
import ConductorDescent.Interval.PowerImages

/-!
# When two projected cycles have the same label set

An exponent prime to the cycle length maps the cycle onto another
cycle of the same length. Two common labels force the same length
and the same image. Each label in the image occurs once per cycle.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval Finset

variable {k m q r : ℕ} {a b c : ℂ} {T : Finset ℂ}

/-- Membership in the projected cycle in terms of the common qth power. -/
theorem projected_member (hk : 0 < k) (ha : a ∈ roots k)
    (qp : q.Prime) (cop : q.Coprime m) :
    c ∈ powerImage m (cycleBag q a) ↔ c ^ q = (a ^ m) ^ q := by
  have forward (z : ℂ) (hz : z ∈ powerImage m (cycleBag q a)) : z ^ q = (a ^ m) ^ q := by
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hz)
    rw [pow_right_comm, cycle_power qp hx, pow_right_comm]
  refine ⟨forward c, ?_⟩
  have nz := pow_ne_zero m (letter_ne_zero hk.ne' ha)
  have sub : powerImage m (cycleBag q a) ⊆ (cycleBag q (a ^ m)).toFinset :=
    fun z h => Multiset.mem_toFinset.mpr (cycle_mem qp nz (forward z h))
  have same := eq_of_subset_of_card_le sub (by
    rw [labels_exact hk ha qp cop]
    exact (Multiset.toFinset_card_le _).trans_eq (card_cycleBag q (a ^ m)))
  rw [same]
  exact fun eq => Multiset.mem_toFinset.mpr (cycle_mem qp nz eq)

/-- Two cycles large enough to overlap in two labels give the same image. -/
theorem same_outside (hk : 0 < k) (ha : a ∈ roots k) (hb : b ∈ roots k)
    (qp : q.Prime) (rp : r.Prime) (qc : q.Coprime m) (rc : r.Coprime m)
    (left : powerImage m (cycleBag q a) ⊆ T) (right : powerImage m (cycleBag r b) ⊆ T)
    (few : T.card + 1 < q + r) :
    q = r ∧ powerImage m (cycleBag q a) = powerImage m (cycleBag r b) := by
  let L := powerImage m (cycleBag q a)
  let R := powerImage m (cycleBag r b)
  have h := card_inter_add_card_union L R
  have l : L.card = q := labels_exact hk ha qp qc
  have s : R.card = r := labels_exact hk hb rp rc
  have u : (L ∪ R).card ≤ T.card := card_le_card (union_subset left right)
  obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.mp (show 1 < (L ∩ R).card by omega)
  have e := (projected_member hk ha qp qc).mp (mem_inter.mp hx).1
  have f := (projected_member hk hb rp rc).mp (mem_inter.mp hx).2
  have eq : q = r := by
    by_contra diff
    apply ne
    exact equal_powers ((Nat.coprime_primes qp rp).mpr diff) qp.pos
      (e.trans ((projected_member hk ha qp qc).mp (mem_inter.mp hy).1).symm)
      (f.trans ((projected_member hk hb rp rc).mp (mem_inter.mp hy).2).symm)
  refine ⟨eq, ?_⟩
  apply Finset.ext
  intro z
  rw [projected_member hk ha qp qc, projected_member hk hb rp rc, ← e, ← f, eq]

theorem count_projected (hk : 0 < k) (ha : a ∈ roots k) (qp : q.Prime) (cop : q.Coprime m)
    (mem : c ∈ powerImage m (cycleBag q a)) : powerCount m c (cycleBag q a) = 1 := by
  have nodup : ((cycleBag q a).map (· ^ m)).Nodup := by
    apply Multiset.toFinset_card_eq_card_iff_nodup.mp
    rw [Multiset.card_map, card_cycleBag]
    exact labels_exact hk ha qp cop
  exact le_antisymm (Multiset.nodup_iff_count_le_one.mp nodup _)
    (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp mem))

theorem count_collapsed (qp : q.Prime) (dv : q ∣ m) (a c : ℂ) :
    powerCount m c (cycleBag q a) = 0 ∨ powerCount m c (cycleBag q a) = q := by
  rw [powerCount, cycle_repeat qp dv, Multiset.count_replicate]
  split <;> simp

end ConductorDescent.SmallNorm
