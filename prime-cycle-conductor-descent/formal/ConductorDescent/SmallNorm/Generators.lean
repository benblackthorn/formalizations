module

public import ConductorDescent.Boundary.Splitting
import ConductorDescent.Interval.Realization

/-!
# Coordinating the three generators

Choose a generator of the 105th roots that realizes prescribed
generators at three, five, and seven. A cycle is independent of
which generator is used to index its entries.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

variable {w u v ξ : ℂ} {p : ℕ}

theorem mod_power (h : IsPrimitiveRoot ξ p) (i : ℕ) : ξ ^ (i % p) = ξ ^ i := by
  rw [h.eq_orderOf, pow_mod_orderOf]

theorem generator (hw : IsPrimitiveRoot w 3) (hu : IsPrimitiveRoot u 5)
    (hv : IsPrimitiveRoot v 7) :
    ∃ ξ : ℂ, IsPrimitiveRoot ξ 105 ∧ ξ ^ 35 = w ∧ ξ ^ 21 = u ∧ ξ ^ 15 = v := by
  let ξ := (w ^ 2 * u) * v
  have canonical (j : ℕ) : ξ ^ j = w ^ ((2 * j) % 3) * u ^ (j % 5) * v ^ (j % 7) := by
    rw [mod_power hw, mod_power hu, mod_power hv, pow_mul]
    simp only [ξ, mul_pow]
  have third : ξ ^ 35 = w := by rw [canonical]; norm_num
  have fifth : ξ ^ 21 = u := by rw [canonical]; norm_num
  have seventh : ξ ^ 15 = v := by rw [canonical]; norm_num
  refine ⟨ξ, ⟨by rw [canonical]; norm_num, fun n h => ?_⟩, third, fifth, seventh⟩
  have a : 3 ∣ n := hw.dvd_of_pow_eq_one n (by rw [← third, pow_right_comm, h, one_pow])
  have b : 5 ∣ n := hu.dvd_of_pow_eq_one n (by rw [← fifth, pow_right_comm, h, one_pow])
  have c : 7 ∣ n := hv.dvd_of_pow_eq_one n (by rw [← seventh, pow_right_comm, h, one_pow])
  exact (by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd
    ((by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd a b) c

theorem cycle_generator [NeZero p] (h : IsPrimitiveRoot ξ p) (z : ℂ) :
    cycleBag p z = rowBag (fun i : Fin p => z * ξ ^ i.val) := by
  obtain ⟨e, he⟩ := Interval.index_roots (root_primitive p (NeZero.ne _))
  obtain ⟨f, hf⟩ := Interval.index_roots h
  let g := e.trans f.symm
  have eq (i) : ξ ^ (g i).val = root p ^ i.val := by
    rw [← hf, ← he, show f (g i) = e i by simp [g]]
  exact Multiset.map_eq_map_of_bij_of_nodup _ _ univ.nodup univ.nodup
    (fun i _ => g i) (fun _ _ => mem_univ_val _) (fun _ _ _ _ hi => g.injective hi)
    (fun j _ => ⟨_, mem_univ_val _, g.apply_symm_apply j⟩)
    (fun i _ => by rw [eq])

end ConductorDescent.SmallNorm
