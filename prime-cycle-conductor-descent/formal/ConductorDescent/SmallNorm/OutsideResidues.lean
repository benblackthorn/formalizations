module

public import ConductorDescent.SmallNorm.OutsideLabels
import ConductorDescent.SmallNorm.FiveLengths
import ConductorDescent.Interval.LagCounts

/-!
# Small multiplicities in an outside cycle

Assume that at most thirteen labels are available after projection by
a multiple of thirty-five. Every uncollapsed prime cycle must have
the same image. At labels in this image with fewer than seven hits,
multiplicities agree modulo five.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval Finset

variable {k m q : ℕ} {X : Multiset ℂ} {a c d : ℂ} {T : Finset ℂ}

theorem high_prime (least : 5 = k.minFac) (dv : 35 ∣ m)
    (qp : q.Prime) (qd : q ∣ k) (out : ¬ q ∣ m) : 11 ≤ q := by
  have lo := Nat.minFac_le_of_dvd qp.two_le qd
  by_contra! short
  have ne : q ≠ 5 := fun e => out (e ▸ dvd_trans (by decide : 5 ∣ 35) dv)
  have ns : q ≠ 7 := fun e => out (e ▸ dvd_trans (by decide : 7 ∣ 35) dv)
  have := prime_to_sixteen qp (by omega) (by omega)
  omega

/-- Inversion preserves the set of projected labels of the large cycle. -/
theorem outside_inverse (hk : 0 < k) (qp : q.Prime) (large : 11 ≤ q)
    (qc : q.Coprime m) (ha : a ∈ roots k) (small : T.card ≤ 13)
    (hit : powerImage m (cycleBag q a) ⊆ T) (rev : ∀ x ∈ T, x⁻¹ ∈ T)
    (mem : c ∈ powerImage m (cycleBag q a)) : c⁻¹ ∈ powerImage m (cycleBag q a) := by
  have hb : a⁻¹ ∈ roots k := by
    change a⁻¹ ^ k = 1
    rw [inv_pow, show a ^ k = 1 from ha, inv_one]
  have sub : powerImage m (cycleBag q a⁻¹) ⊆ T := by
    intro x hx
    have h := (projected_member hk hb qp qc).mp hx
    have e : x⁻¹ ∈ powerImage m (cycleBag q a) := by
      rw [projected_member hk ha qp qc, inv_pow, h, inv_pow, inv_pow, inv_inv]
    exact inv_inv x ▸ rev _ (hit e)
  have same := (same_outside hk ha hb qp qp qc qc hit sub (by omega)).2
  rw [same, projected_member hk hb qp qc, inv_pow, inv_pow, inv_pow,
    (projected_member hk ha qp qc).mp mem]

theorem outside_not_fixed (ho : Odd k) (qp : q.Prime) (qd : q ∣ k)
    (qc : q.Coprime m) (ha : a ∈ roots k) (mem : c ∈ powerImage m (cycleBag q a))
    (ne : c ≠ 1) : c⁻¹ ≠ c := by
  have power : c ^ k = 1 := by
    have same := (projected_member ho.pos ha qp qc).mp mem
    obtain ⟨r, eq⟩ := qd
    rw [eq, pow_mul, same, ← pow_mul, ← eq]
    exact letter_pow ha
  intro self
  rcases inv_eq_self₀.mp self with neg | zero | one
  · rw [neg, ho.neg_one_pow] at power
    exact (by norm_num : (-1 : ℂ) ≠ 1) power
  · rw [zero, zero_pow ho.pos.ne'] at power
    exact zero_ne_one power
  exact ne one

theorem outside_residue (hk : 0 < k) (least : 5 = k.minFac) (dv : 35 ∣ m)
    (qp : q.Prime) (large : 11 ≤ q) (qc : q.Coprime m) (ha : a ∈ roots k)
    (small : T.card ≤ 13) (hit : powerImage m (cycleBag q a) ⊆ T)
    (left : c ∈ powerImage m (cycleBag q a)) (right : d ∈ powerImage m (cycleBag q a))
    (cyc : Cycles k X) (cover : powerImage m X ⊆ T)
    (lc : powerCount m c X < 7) (rc : powerCount m d X < 7) :
    powerCount m c X % 5 = powerCount m d X % 5 := by
  induction cyc with
  | nil => rfl
  | @cons r b rp rd hb Y _ ih =>
    have sub : powerImage m (cycleBag r b) ⊆ T :=
      (labels_mono _ (le_self_add : cycleBag r b ≤ _ + Y)).trans cover
    rw [powerCount_add] at lc rc ⊢
    rw [powerCount_add]
    have tail := ih ((labels_mono _ (le_add_self : Y ≤ cycleBag r b + Y)).trans cover)
      (by omega) (by omega)
    by_cases div : r ∣ m
    · have l := count_collapsed rp div b c
      have h := count_collapsed rp div b d
      have low := Nat.minFac_le_of_dvd rp.two_le rd
      have : r = 5 ∨ 7 ≤ r := by
        by_contra! bad
        have := prime_to_sixteen rp (by omega) (by omega)
        omega
      omega
    have cop := rp.coprime_iff_not_dvd.mpr div
    have := high_prime least dv rp rd div
    have same := (same_outside hk ha hb qp rp qc cop hit sub (by omega)).2
    rw [count_projected hk hb rp cop (same ▸ left), count_projected hk hb rp cop (same ▸ right)]
    omega

end ConductorDescent.SmallNorm
