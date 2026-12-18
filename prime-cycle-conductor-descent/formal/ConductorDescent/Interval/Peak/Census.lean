module

public import ConductorDescent.Interval.SubgroupCuts
import ConductorDescent.Interval.SingleCuts

/-!
# Pairing the two exceptional crossing counts
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

namespace Exit

/-- Counts of exits from two sets of size $2p$. -/
structure Census (p : ℕ) (S T : Finset G) : Prop where
  lo : 11 ≤ p
  n : Fintype.card G = 4*p-1
  a : S.card = 2*p
  b : T.card = 2*p
  dv : ∀ t, p ∣ cross S t + cross T t

variable {S T : Finset G}

/-- Right lags with exactly k exits from S and T in total. -/
@[expose] noncomputable def lags (S T : Finset G) (k : ℕ) :=
  univ.filter fun t => cross S t + cross T t = k

theorem mem_lags {k : ℕ} {t : G} :
    t ∈ lags S T k ↔ cross S t + cross T t = k := by simp [lags]

theorem Census.equal (c : Census p S T) :
    (lags S T (3*p)).card = (lags S T p).card := by
  have pos : 0 < p := by have := c.lo; omega
  have term (t : G) :
      cross S t + cross T t + (if t = 1 then 2*p else 0) +
      (if cross S t + cross T t = p then 1 else 0)*p =
      2*p + (if cross S t + cross T t = 3*p then 1 else 0)*p := by
    by_cases e : t = 1
    · subst t
      simp [cross_one,pos.ne',pos.ne]
    have cases := crossing_three c.n c.a c.b c.dv t e
    split_ifs <;> simp only [zero_mul,one_mul] <;> omega
  have total := subgroup_total c.n c.a c.b c.dv univ (mem_univ _) (fun t _ => mem_univ _)
  have sum := sum_congr (s₁ := univ) rfl (fun t _ => term t)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← sum_add_distrib (f := fun x => cross S x),← sum_mul (a := p),← sum_mul (a := p),
    sum_ite_eq' univ,ite_eq_left (mem_univ _),total,
    sum_const,smul_eq_mul,mul_assoc,← sum_mul] at sum
  apply Nat.eq_of_mul_eq_mul_right pos
  rw [lags,lags,card_filter,card_filter]
  exact (Nat.add_left_cancel sum).symm

theorem Census.squares (c : Census p S T) :
    (lags S T (3*p)).image (fun x => x^2) = lags S T p := by
  apply eq_of_subset_of_card_le
  · apply image_subset_iff.mpr
    intro x hx
    rw [mem_lags] at hx ⊢
    apply crossing_drop c.n c.a c.b c.dv x _ hx
    intro e
    rw [e,cross_one,cross_one] at hx
    have := c.lo
    omega
  rw [card_image_of_injective _ (square_inj c.n),c.equal]

theorem reverse_lag {k : ℕ} {t : G} (ht : t ∈ lags S T k) : t⁻¹ ∈ lags S T k := by
  have rev (R : Finset G) : cross R t⁻¹ = cross R t := by
    have e := cross_add_overlap R t⁻¹
    rw [cuts_inv] at e
    exact Nat.add_right_cancel (e.trans (cross_add_overlap R t).symm)
  rwa [mem_lags,rev,rev,← mem_lags]

end Exit

end ConductorDescent.Interval.Peak
