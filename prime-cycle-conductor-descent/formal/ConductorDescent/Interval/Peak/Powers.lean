module

public import ConductorDescent.Interval.Peak.Generator

/-!
# Reading the cosets in cyclic order
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

namespace Rectangle

open scoped Pointwise

variable {K A B C D H J : Finset G} {m h : ℕ}

variable {t u a : G}

theorem forward (q : Frame p K m H J) (ht : t ∈ near K H.card) (out : t ∉ H)
    (n : ℕ) (hu : u ∈ H) : t^n*u*(t^n)⁻¹ ∈ H := by
  have ne : t⁻¹ ∉ H := fun h => out (by simpa using q.left.inv h)
  simpa only [inv_pow,inv_inv] using past q (nearby_inv.mpr ht) ne n hu

theorem powers (q : Frame p K m H J) (ht : t ∈ near K H.card) (out : t ∉ H)
    (x : G) : ∃ i : ℕ, (t^i)⁻¹*x ∈ H := by
  let W := univ.filter fun x => ∃ i : ℕ, (t^i)⁻¹*x ∈ H
  have mem {z : G} : z ∈ W ↔ ∃ i : ℕ, (t^i)⁻¹*z ∈ H := by
    simp only [W,mem_filter,mem_univ,true_and]
  have unit : 1 ∈ W := mem.mpr ⟨0,by simpa using q.left.unit⟩
  have base : H ⊆ periods W := by
    intro u hu
    apply period_mem.mpr
    intro z hz
    obtain ⟨i,e⟩ := mem.mp hz
    exact mem.mpr ⟨i,by rw [← mul_assoc];exact q.left.mul e hu⟩
  have next : t ∈ periods W := by
    apply period_mem.mpr
    intro z hz
    obtain ⟨i,e⟩ := mem.mp hz
    apply mem.mpr
    refine ⟨i+1,?_⟩
    rw [pow_succ,mul_inv_rev]
    simpa only [mul_assoc] using normalizes q ht out e
  have sub {z : G} (hz : z ∈ periods W) : ({z} : Finset G)*H ⊆ periods W := by
    intro v hv
    simpa using (period_group W).mul hz (base (ClosedGroup.member.mp hv))
  have moves : near K H.card ⊆ periods W := by
    rw [all_moves q ht out]
    exact union_subset base (union_subset (sub next) (sub ((period_group W).inv next)))
  have eq := generates q ⟨_,ht,out⟩ (period_group W) moves
  apply mem.mp
  simpa using period_mem.mp (show x ∈ periods W by rw [eq];exact mem_univ _) _ unit

theorem first_power (q : Frame p K m H J) (ht : t ∈ near K H.card) (out : t ∉ H)
    (x : G) : ∃ i : ℕ, (t^i)⁻¹*x ∈ H ∧ ∀ j < i, (t^j)⁻¹*x ∉ H := by
  have ex := powers q ht out x
  exact ⟨_,Nat.find_spec ex,fun _ h => Nat.find_min ex h⟩

theorem full_turn (q : Frame p K m H J) (ht : t ∈ near K H.card) (out : t ∉ H)
    {i j : ℕ} (hi : (t^i)⁻¹*a ∈ H) (hj : (t^j)⁻¹*a⁻¹ ∈ H) : t^(i+j) ∈ H := by
  have v := q.left.mul (past q ht out j hi) hj
  rw [← mul_assoc,mul_inv_cancel_right,mul_assoc,mul_assoc,mul_inv_cancel,mul_one,
    ← mul_inv_rev,← pow_add] at v
  simpa using q.left.inv v

end Rectangle

end ConductorDescent.Interval.Peak
