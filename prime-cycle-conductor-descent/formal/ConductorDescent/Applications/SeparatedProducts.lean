module

public import ConductorDescent.Applications.PrimeBlocks

/-!
# Products from disjoint prime cycles

Fix two blocks of distinct prime lengths. At a given lag at most one
ordered pair from the first block to the second contributes to a given
translated prime cycle. Powers using the opposite block length separate
the terms.
-/

public section

namespace ConductorDescent

open Boundary

variable {p q r : ℕ} {G : Type*} [Group G]
  {A : G → ℂ} {S T : Finset G}

/-- A nonzero letter is determined by two coprime powers. -/
theorem determined_by_powers {a b : ℂ} (hb : b ≠ 0) (hc : p.Coprime r)
    (hp : a ^ p = b ^ p) (hr : a ^ r = b ^ r) : a = b := by
  have hg : (a / b) ^ p.gcd r = 1 := by
    rw [pow_gcd_eq_one, div_pow, div_pow, hp, hr,
      div_self (pow_ne_zero _ hb), div_self (pow_ne_zero _ hb)]
    exact ⟨rfl, rfl⟩
  rw [hc, pow_one] at hg
  exact eq_of_div_eq_one hg

/-- A product directed from the first site to the second. -/
@[expose]
noncomputable def directedProduct (W : G → ℂ) (z : G × G) : ℂ :=
  W z.1 * star (W z.2)

private theorem same_crossing (hA : ∀ x, A x ≠ 0)
    (hp : p.Prime) (hq : q.Prime) (hd : p ≠ q) (hr : r.Prime)
    (hS : PrimeBlock A p S) (hT : PrimeBlock A q T)
    {x y u v : G} (hx : x ∈ S) (hy : y ∈ T) (hu : u ∈ S) (hv : v ∈ T)
    (ht : x⁻¹ * y = u⁻¹ * v)
    (he : directedProduct A (x, y) ^ r = directedProduct A (u, v) ^ r) :
    (x, y) = (u, v) := by
  simp only [directedProduct, mul_pow] at he
  by_cases h : p = r
  · subst r
    rw [hS.same x hx u hu, mul_right_inj' (pow_ne_zero _ (hA u)),
      ← star_pow, ← star_pow] at he
    have hc := (Nat.coprime_primes hq hp).mpr hd.symm
    have hy' := hT.inj y hy v hv
      (determined_by_powers (hA v) hc (hT.same y hy v hv) (star_injective he))
    subst v
    exact Prod.ext (inv_injective (mul_right_cancel ht)) rfl
  · have hc := (Nat.coprime_primes hp hr).mpr h
    have hc' := hc.mul_right ((Nat.coprime_primes hp hq).mpr hd)
    have hh := congrArg (fun z : ℂ => z ^ q) he
    rw [mul_pow, mul_pow, pow_right_comm (star _), pow_right_comm (star _ : ℂ) r q,
      ← star_pow (A y) q, ← star_pow (A v) q, hT.same y hy v hv,
      mul_left_inj' (pow_ne_zero _ (star_ne_zero.mpr (pow_ne_zero _ (hA v)))),
      ← pow_mul, ← pow_mul] at hh
    have hx' := hS.inj x hx u hu (determined_by_powers (hA u) hc' (hS.same x hx u hu) hh)
    subst u
    exact Prod.ext rfl (mul_left_cancel ht)

/-- Restrict the rectangle to one lag and one cycle. -/
theorem one_crossing [DecidableEq G] (hA : ∀ x, A x ≠ 0)
    (hp : p.Prime) (hq : q.Prime) (hd : p ≠ q) (hr : r.Prime)
    (hS : PrimeBlock A p S) (hT : PrimeBlock A q T) (t : G) (a : ℂ) :
    (((S ×ˢ T).filter fun z => z.1⁻¹ * z.2 = t).filter
      fun z => directedProduct A z ∈ cycleBag r a).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  rintro ⟨x, y⟩ h₁ ⟨u, v⟩ h₂
  simp only [Finset.mem_filter, Finset.mem_product] at h₁ h₂
  obtain ⟨⟨⟨hx, hy⟩, ht⟩, he⟩ := h₁
  obtain ⟨⟨⟨hu, hv⟩, hs⟩, hf⟩ := h₂
  exact same_crossing hA hp hq hd hr hS hT hx hy hu hv (ht.trans hs.symm)
    ((cycle_power hr he).trans (cycle_power hr hf).symm)

end ConductorDescent
