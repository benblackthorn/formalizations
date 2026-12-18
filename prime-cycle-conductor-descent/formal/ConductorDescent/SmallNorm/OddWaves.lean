module

public import ConductorDescent.SmallNorm.WaveBounds
import ConductorDescent.Boundary.Conjugation
import ConductorDescent.SmallNorm.IntegralSums

/-!
# The active involution

At the minus sign the diagonal drops to one. Two nonzero
coefficients in a direction must coincide, since a unit power
would otherwise separate them. A singleton in either direction
forces the difference coefficients to be powers of a fifth root,
contradicting positivity at the sign or the zero total. Two
coinciding pairs would make a half an integral sum of roots.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Wave

open Boundary Finset

variable {k : ℕ} {x y z w : ℂ}

theorem no_half (hk : 0 < k) (hx : x ∈ AddSubgroup.closure (roots k)) (eq : 2 * x = 1) :
    False := by
  have nz : x ≠ 0 := by intro e; rw [e] at eq; norm_num at eq
  have scale : 4 * (x * star x) = 1 := by
    have next := congrArg star eq
    rw [star_mul', star_ofNat, star_one] at next
    linear_combination 2 * x * next + eq
  have bound := support_bound hk (fun _ : Fin 4 => x) (fun _ => hx) (n := 1)
    (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num; exact scale)
  rw [filter_true_of_mem (fun _ _ => nz), card_univ, Fintype.card_fin] at bound
  omega

/-- Five-cycle data for a difference with diagonal one. -/
@[expose]
def Sharp (k : ℕ) (x y z w : ℂ) : Prop :=
  ∀ n : ℕ, n.Coprime k → Tight (x ^ n - y ^ n) (z ^ n - w ^ n)

private theorem choice (ho : Odd k) (hx : Term k x) (hy : Term k y)
    (sharp : Sharp k x y z w) :
    x = y ∨ x = 0 ∧ y ∈ roots k ∨ x ∈ roots k ∧ y = 0 := by
  rcases hx with rfl | a <;> rcases hy with rfl | b
  · exact .inl rfl
  · exact .inr (.inl ⟨rfl, b⟩)
  · exact .inr (.inr ⟨a, rfl⟩)
  left
  by_contra diff
  obtain ⟨n, cop, big, _⟩ := far_pair ho a b diff
  have := (sharp n cop).1
  nlinarith [norm_nonneg (x ^ n - y ^ n)]

private theorem equality (ho : Odd k) (hx : Term k x) (hy : Term k y)
    (sharp : Sharp k x y z w) (eq : x - y = 1) : x = 1 ∧ y = 0 := by
  rcases choice ho hx hy sharp with e | ⟨rfl, h⟩ | ⟨_, rfl⟩
  · rw [e, sub_self] at eq
    exact (zero_ne_one eq).elim
  · have bad : (-1 : ℂ) ^ k = 1 := by
      rw [show (-1 : ℂ) = y by linear_combination eq]
      exact h
    rw [ho.neg_one_pow] at bad
    norm_num at bad
  exact ⟨by simpa using eq, rfl⟩

private theorem single (ho : Odd k) (hx : Term k x) (hy : Term k y)
    (sharp : Sharp k x y z w) (diff : x ≠ y)
    (sign : 1 + (x - y) + star (x - y) + (z - w) + star (z - w) ≠ 0) :
    x = 1 ∧ y = 0 ∧ z - w = 1 := by
  have unit : ‖x - y‖ = 1 := by
    rcases (choice ho hx hy sharp).resolve_left diff with ⟨rfl, h⟩ | ⟨h, rfl⟩
    · rw [zero_sub, norm_neg, norm_one ho h]
    rw [sub_zero, norm_one ho h]
  have tight := sharp 1 (by simp)
  simp only [pow_one] at tight
  obtain ⟨same, five⟩ := tight.2 unit
  have eq : x - y = 1 := by
    by_contra ne
    apply sign
    rw [same, star_pow, ← star_four five]
    have third : ((x - y) ^ 4) ^ 2 = (x - y) ^ 3 := by
      rw [← pow_mul, show 4 * 2 = 5 + 3 from rfl, pow_add, five, one_mul]
    rw [third]
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination five
  have left := equality ho hx hy sharp eq
  exact ⟨left.1, left.2, by rw [same, eq, one_pow]⟩

private theorem span (hx : Term k x) : x + star x ∈ AddSubgroup.closure (roots k) := by
  rcases hx with rfl | h
  · simp
  exact AddSubgroup.add_mem _ (AddSubgroup.subset_closure h)
    (AddSubgroup.subset_closure (star_letter h))

theorem odd_waves (ho : Odd k)
    (hx : Term k x) (hy : Term k y) (hz : Term k z) (hw : Term k w)
    (zero : 1 + (x + star x + (y + star y)) + (z + star z + (w + star w)) = 0)
    (sign : 1 + (x - y) + star (x - y) + (z - w) + star (z - w) ≠ 0)
    (first : Sharp k x y z w) (second : Sharp k z w (star x) (star y)) : False := by
  by_cases e : x = y
  · by_cases f : z = w
    · apply no_half ho.pos (AddSubgroup.neg_mem _ (AddSubgroup.add_mem _ (span hx) (span hz)))
      rw [← e, ← f] at zero
      linear_combination -zero
    have rev : 1 + (z - w) + star (z - w) + (star x - star y) + star (star x - star y) ≠ 0 := by
      intro bad
      apply sign
      rw [← star_sub, star_star] at bad
      linear_combination bad
    have bad := (single ho hz hw second f rev).2.2
    rw [e, sub_self] at bad
    exact zero_ne_one bad
  obtain ⟨rfl, rfl, eq⟩ := single ho hx hy first e sign
  obtain ⟨rfl, rfl⟩ := equality ho hz hw second eq
  norm_num at zero

end ConductorDescent.SmallNorm.Time.Ten.Wave
