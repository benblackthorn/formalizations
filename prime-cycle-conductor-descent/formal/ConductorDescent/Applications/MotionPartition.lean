module

import ConductorDescent.Interval.Realization
public import ConductorDescent.Statements.Cycles
public import ConductorDescent.Boundary.Roots

/-!
# Partitions with constant height on each pentagon

The partition of a moving list can be chosen independently of
the unit parameter. At one primitive root of sufficiently large
order, equal fifth powers force equal heights. Removing that
parameter leaves a partition of the original letters.
-/

public section

namespace ConductorDescent.Motion

/-- In each slot the heights are constant and the letters traverse
a single pentagon. -/
@[expose]
def Partition {ι : Type*} (r : ℕ) (W : ι → ℂ) (H : ι → ℤ) : Prop :=
  ∃ (e : Fin r × Fin 5 ≃ ι) (a : Fin r → ℂ) (b : Fin r → ℤ),
    (∀ i, ‖a i‖ = 1) ∧ ∀ i j,
      W (e (i, j)) = a i * Boundary.root 5 ^ j.val ∧ H (e (i, j)) = b i

variable {ι : Type*} {r q : ℕ} {W : ι → ℂ} {H : ι → ℤ}

theorem Partition.moves (hp : Partition r W H) (z : ℂ) (hz : ‖z‖ = 1) :
    SplitsIntoCycles r 5 (fun i => W i * z ^ H i) := by
  obtain ⟨e, a, b, ha, he⟩ := hp
  obtain ⟨d, hd⟩ := Interval.index_roots (Boundary.root_primitive 5 (by decide))
  refine ⟨fun i => a i * z ^ b i, fun i => ?_,
    (Equiv.prodCongr (.refl _) d.symm).trans e, ?_⟩
  · rw [norm_mul, ha, norm_zpow, hz, one_zpow, one_mul]
  intro i x
  have hx := hd (d.symm x)
  rw [d.apply_symm_apply] at hx
  change W (e (i, d.symm x)) * z ^ H (e (i, d.symm x)) = _
  rw [(he _ _).1, (he _ _).2, hx, mul_right_comm]

private theorem same_height {m : ℕ} {z : ℂ} (hq : q ≠ 0)
    (hz : IsPrimitiveRoot z (q * 5 * m)) (hm : 0 < m)
    (hw : IsRow q W) {i j : ι} (hl : (H i - H j).natAbs < m)
    (he : W i * z ^ H i = W j * z ^ H j * Boundary.root 5 ^ r) :
    H i = H j := by
  have hpos : 0 < q * 5 * m := by positivity
  have hk := hz.pow hpos (show q * 5 * m = q * 5 * m from rfl)
  have hn := hk.ne_zero hm.ne'
  have h₁ (x) : (W x * z ^ H x) ^ (q * 5) = (z ^ (q * 5)) ^ H x := by
    rw [mul_pow, Boundary.letter_of_dvd (dvd_mul_right _ _) (hw x), one_mul,
      ← zpow_natCast, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
  have h₂ : (Boundary.root 5 ^ r) ^ (q * 5) = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, mul_comm q, pow_mul,
      (Boundary.root_primitive 5 (by decide)).pow_eq_one, one_pow, one_pow]
  have he' := congrArg (fun a : ℂ => a ^ (q * 5)) he
  rw [h₁, mul_pow, h₁, h₂, mul_one] at he'
  have hd : (m : ℤ) ∣ H i - H j := by
    rw [← hk.zpow_eq_one_iff_dvd, zpow_sub₀ hn, he', div_self (zpow_ne_zero _ hn)]
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using hl))

theorem partition_of_motion [Fintype ι] (hq : q ≠ 0) (hw : IsRow q W)
    (h : ∀ z : ℂ, ‖z‖ = 1 → SplitsIntoCycles r 5 (fun i => W i * z ^ H i)) :
    Partition r W H := by
  let n := ∑ i, (H i).natAbs
  let m := n + n + 1
  have hl (i) : (H i).natAbs ≤ n :=
    Finset.single_le_sum (f := fun x => (H x).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have hm : 0 < m := Nat.succ_pos _
  let z := Boundary.root (q * 5 * m)
  have hz : IsPrimitiveRoot z (q * 5 * m) := Boundary.root_primitive _ (by positivity)
  have hu := Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one (by positivity)
  obtain ⟨c, _, f, hf⟩ := h z hu
  obtain ⟨d, hd⟩ := Interval.index_roots (Boundary.root_primitive 5 (by decide))
  let e := (Equiv.prodCongr (Equiv.refl (Fin r)) d).trans f
  have he (i j) : W (e (i, j)) * z ^ H (e (i, j)) = c i * Boundary.root 5 ^ j.val := by
    change W (f (i, d j)) * z ^ H (f (i, d j)) = _
    exact (hf i (d j)).trans (congrArg (c i * ·) (hd j))
  refine ⟨e, fun i => W (e (i, 0)), fun i => H (e (i, 0)),
    fun i => Complex.norm_eq_one_of_pow_eq_one (hw _) hq, fun i j => ?_⟩
  have h₀ := he i 0
  rw [Fin.val_zero, pow_zero, mul_one] at h₀
  have h₁ := he i j
  rw [← h₀] at h₁
  have heq := same_height hq hz hm hw
    ((Int.natAbs_sub_le _ _).trans_lt (Nat.lt_succ_of_le (Nat.add_le_add (hl _) (hl _)))) h₁
  refine ⟨?_, heq⟩
  rw [heq, mul_right_comm (W (e (i, 0)))] at h₁
  exact mul_right_cancel₀ (zpow_ne_zero _ (hz.ne_zero (by positivity))) h₁

end ConductorDescent.Motion
