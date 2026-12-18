module

public import ConductorDescent.Further.Range.Capacity
public import ConductorDescent.Interval.PowerImages

/-!
# A rectangle of products from cycles of distinct prime lengths

The product map on the rectangle is injective and the qr-th power
is constant. If this power is nontrivial, there is at most one point of
prime order.
-/

public section

namespace ConductorDescent.Further.Range

open Boundary ConductorDescent.Interval Finset
open scoped Classical

universe u

variable {k p q r : ℕ} {G : Type u} {A B : G → ℂ} {S T : Finset G}

private theorem same_power {x y x' y' : G} (left : Block A q S) (right : Block A r T)
    (h : (x, y) ∈ S ×ˢ T) (h' : (x', y') ∈ S ×ˢ T) :
    (A x / A y) ^ (q * r) = (A x' / A y') ^ (q * r) := by
  obtain ⟨u, v⟩ := mem_product.mp h
  obtain ⟨u', v'⟩ := mem_product.mp h'
  have f : A x ^ (q * r) = A x' ^ (q * r) := by
    rw [pow_mul, pow_mul, left.2 _ u _ u']
  have g : A y ^ (q * r) = A y' ^ (q * r) := by
    rw [mul_comm, pow_mul, pow_mul, right.2 _ v _ v']
  rw [div_pow, div_pow, f, g]

/-- A rectangle from distinct lengths has no repeated ratio. -/
theorem ratios_injective (qp : q.Prime) (rp : r.Prime) (diff : q ≠ r)
    (nz : ∀ x, A x ≠ 0) (left : Block A q S) (right : Block A r T) :
    Set.InjOn (fun z : G × G => A z.1 / A z.2) ↑(S ×ˢ T) := by
  rintro ⟨x, y⟩ h ⟨x', y'⟩ h' eq
  obtain ⟨u, v⟩ := mem_product.mp h
  obtain ⟨u', v'⟩ := mem_product.mp h'
  change A x / A y = A x' / A y' at eq
  obtain alt := power_ratio (nz x') (nz y) (nz y') qp rp diff qp
    (left.2 _ u _ u') (right.2 _ v _ v') (congrArg (· ^ q) eq)
  rw [div_eq_div_iff (nz y) (nz y')] at eq
  apply Prod.ext
  · apply left.1 u u'
    rcases alt with h | h
    · exact h
    rw [h] at eq
    exact mul_right_cancel₀ (nz _) eq
  · apply right.1 v v'
    rcases alt with h | h
    · rw [h] at eq
      exact (mul_left_cancel₀ (nz _) eq).symm
    exact h

theorem prime_of_not_charged {z : ℂ} (bad : ¬Charged z) :
    ∃ m : ℕ, m.Prime ∧ z ^ m = 1 ∧ z ≠ 1 := by
  unfold Charged at bad
  push Not at bad
  exact bad

theorem off_subgroup (qp : q.Prime) (rp : r.Prime) (diff : q ≠ r)
    (nz : ∀ x, A x ≠ 0) (left : Block A q S) (right : Block A r T)
    {a : G × G} (ha : a ∈ S ×ˢ T) (out : (A a.1 / A a.2) ^ (q * r) ≠ 1) :
    ((S ×ˢ T).filter fun z => ¬Charged (A z.1 / A z.2)).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx, bx⟩ := mem_filter.mp hx
  obtain ⟨hy, by'⟩ := mem_filter.mp hy
  obtain ⟨m, mp, xm, _⟩ := prime_of_not_charged bx
  obtain ⟨n, np, yn, _⟩ := prime_of_not_charged by'
  have outside : (A x.1 / A x.2) ^ (q * r) ≠ 1 := (same_power left right ha hx) ▸ out
  have eq := same_power left right hx hy
  have same : m = n := by
    by_contra ne
    apply outside
    exact coprime_roots ((Nat.coprime_primes mp np).mpr ne)
      (by rw [pow_right_comm, xm, one_pow]) (by rw [eq, pow_right_comm, yn, one_pow])
  subst n
  have cop : m.Coprime (q * r) := mp.coprime_iff_not_dvd.mpr (by
    rintro ⟨t, h⟩
    apply outside
    rw [h, pow_mul, xm, one_pow])
  exact ratios_injective qp rp diff nz left right hx hy (equal_powers cop mp.pos
    (xm.trans yn.symm) eq)


end ConductorDescent.Further.Range
