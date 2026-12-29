module

public import BHSecantMarkedStatement

import BHSecantPhysical
import BHInversion
import BHTransposition

public section

namespace Butson.Secant

open Equiv Finset

private theorem sum_at_origin {p : ℕ} [Fact p.Prime] (f : ZMod p → ℕ) (a d : ℕ)
    (h : f 0 = a) (g : ∀ c, c ≠ 0 → f c = d) :
    (∑ c, f c) = a + (p - 1) * d := by
  rw [← add_sum_erase _ _ (mem_univ 0), h]
  have he : (∑ c ∈ univ.erase (0 : ZMod p), f c) = ∑ _c ∈ univ.erase (0 : ZMod p), d :=
    sum_congr rfl fun c hc => g c (mem_erase.mp hc).1
  rw [he, sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card, smul_eq_mul]

private theorem inversion_arithmetic (p : ℕ) (hp : 5 ≤ p) :
    (2 * p ^ 2 - p + (p - 1) * (p + (p - 1) * 3) - (2 * p ^ 2 - 1),
     3 * p ^ 2 - 2 * p + (p - 1) * (2 + (p - 1) * 1) - (2 * p ^ 2 - 1)) =
     (4 * (p - 1)^2, 2 * p * (p - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [show 5 + k - 1 = 4 + k by omega]
  have a : 2 * (5 + k) ^ 2 - (5 + k) = 45 + 19 * k + 2*k^2 :=
    Nat.sub_eq_of_eq_add (by ring)
  have b : 3 * (5 + k) ^ 2 - 2 * (5 + k) = 65 + 28*k + 3*k^2 :=
    Nat.sub_eq_of_eq_add (by ring)
  have c : 2 * (5 + k) ^ 2 - 1 = 49 + 20*k + 2*k^2 :=
    Nat.sub_eq_of_eq_add (by ring)
  rw [a,b,c]
  exact Prod.ext (Nat.sub_eq_of_eq_add (by dsimp; ring)) (Nat.sub_eq_of_eq_add (by dsimp; ring))

/-- Sum the inversion counts over all centres and transfer both pairs to the given matrices. -/
theorem marked_examples : MarkedExamples := by
  intro p inst hp
  obtain ⟨h0, k0, h⟩ := inversion_counts p hp
  obtain ⟨_, _, _, _, hd⟩ := physical_ranks (Equiv.inv (ZMod p))
  obtain ⟨_, _, _, _, he⟩ := physical_ranks (swap (0 : ZMod p) 1)
  obtain ⟨_, _, hb, hm⟩ := Transposition.totals p hp
  refine ⟨hd.trans ?_, he.trans (Prod.ext hb hm)⟩
  rw [realCount, rationalCount, sum_at_origin _ p 3 h0 (fun c hc => (h c hc).1),
    sum_at_origin _ 2 1 k0 (fun c hc => (h c hc).2)]
  exact inversion_arithmetic p hp

end Butson.Secant
