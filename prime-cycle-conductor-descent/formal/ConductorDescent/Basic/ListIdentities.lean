module

public import ConductorDescent.Boundary.Shortage

/-!
# Finite sums, cycle origins and reversal of a lag
-/

public section

namespace ConductorDescent

open Boundary Finset

universe u

theorem sum_map_star (Y : Multiset ℂ) : (Y.map star).sum = star Y.sum := by
  induction Y using Multiset.induction_on with
  | empty => simp
  | cons a Y ih => rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, star_add, ih]

theorem mass_except {r : ℕ} (Y : Fin r → Multiset ℂ) (u i : Fin r)
    (least : ∀ j, (Y u).card ≤ (Y j).card) :
    (r - 1) * (Y u).card + (Y i).card ≤ ∑ j, (Y j).card := by
  have e := sum_le_sum (s := univ.erase i) (f := fun _ : Fin r => (Y u).card)
    (fun j _ => least j)
  rw [← sum_erase_add univ _ (mem_univ i)]
  exact Nat.add_le_add_right (by simpa [card_erase_of_mem (mem_univ i)] using e) _

theorem triple_ones {Y : Multiset ℂ} (size : Y.card = 3) (tel : Y.prod = 1) :
    Y.count 1 = 0 ∨ Y.count 1 = 1 ∨ Y.count 1 = 3 := by
  obtain ⟨x, y, z, rfl⟩ := Multiset.card_eq_three.mp size
  by_cases a : x = 1 <;> by_cases b : y = 1 <;> by_cases c : z = 1 <;>
    simp_all [eq_comm]

theorem cycle_origin {q : ℕ} (qp : q.Prime) (z : ℂ) : z ∈ cycleBag q z := by
  unfold cycleBag rowBag
  exact Multiset.mem_map.mpr ⟨⟨0, qp.pos⟩, mem_univ_val _, by simp⟩

variable {G : Type u} [Fintype G] [Group G]

theorem autocorrelation_inverse (W : G → ℂ) (t : G) :
    autocorrelation W t⁻¹ = star (autocorrelation W t) := by
  rw [autocorrelation, autocorrelation, star_sum, ← Equiv.sum_comp (Equiv.mulRight t)]
  simp only [Equiv.coe_mulRight, mul_inv_cancel_right, star_mul, star_star]

end ConductorDescent
