module

public import BHT10PrimeBand

public section

/- Literal bit order. No normalizing factor, row permutation or conjugation
   of the bottom block is built into the Gram computation. -/
noncomputable section
open scoped ComplexConjugate

namespace BHT10.Fourier

variable {p : ℕ} [Fact p.Prime]

theorem mark_power (x : ZMod p) : mark x ^ p = 1 := by
  rw [mark, ← pow_mul, Nat.mul_comm, pow_mul, (primitive p).pow_eq_one, one_pow]

theorem mark_size (x : ZMod p) : mark x * conj (mark x) = 1 := by
  rw [mark_conj, ← mark_add, add_neg_cancel, mark_zero]

theorem entry_power (i c : Axis p) : (seed p i c)^(2*p) = 1 := by
  rcases i with ⟨s,a⟩
  rcases c with ⟨t,j⟩
  have e (z : ℂ) : z^(2*p) = (z^p)^2 := by rw [Nat.mul_comm, pow_mul]
  have en (z : ℂ) : (-z)^(2*p) = z^(2*p) := by rw [pow_mul, pow_mul, neg_sq]
  cases s <;> cases t <;> simp [seed, en] <;> rw [e, mark_power, one_pow]

theorem entry_size (i c : Axis p) : seed p i c * conj (seed p i c) = 1 := by
  rcases i with ⟨s,a⟩
  rcases c with ⟨t,j⟩
  cases s <;> cases t <;> simp [seed, map_neg, mark_size]

/-- Inner product of two seed rows with conjugation on the second. -/
@[expose] def gram (i k : Axis p) : ℂ := ∑ c, seed p i c * conj (seed p k c)

private theorem sum_bits (f : Axis p → ℂ) :
    ∑ c, f c = ∑ j, (f (false,j) + f (true,j)) := by
  rw [Fintype.sum_prod_type, show (Finset.univ : Finset Bool) = {false,true} by decide,
    Finset.sum_insert (by decide : false ∉ ({true} : Finset Bool)), Finset.sum_singleton,
    Finset.sum_add_distrib]

theorem gram_same (s : Bool) (a b : ZMod p) :
    gram (s,a) (s,b) = 2 * ∑ j : ZMod p, mark (j * (a-b)) := by
  let f := fun c => seed p (s,a) c * conj (seed p (s,b) c)
  change ∑ c, f c = _
  rw [sum_bits f, ← Equiv.sum_comp (twist (p := p) s)
    (fun j => f (false,j) + f (true,j)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have e : mark (j*(a-b)) = mark (a*j) * conj (mark (b*j)) := by
    rw [show j*(a-b) = a*j + -(b*j) by ring, mark_add, mark_conj]
  rw [e]
  cases s <;> simp [f, seed, twist, key, map_neg, two_mul]

theorem gram_mixed {s t : Bool} (h : s ≠ t) (a b : ZMod p) :
    gram (s,a) (t,b) = 0 := by
  rw [gram, sum_bits]
  apply Finset.sum_eq_zero
  intro j _
  cases s <;> cases t
  · exact (h rfl).elim
  · simp [seed, map_neg]
  · simp [seed]
  · exact (h rfl).elim

theorem seed_gram (i k : Axis p) :
    gram i k = if i = k then ((2*p : ℕ) : ℂ) else 0 := by
  rcases i with ⟨s,a⟩
  rcases k with ⟨t,b⟩
  by_cases e : s = t
  · subst t
    rw [gram_same, ortho]
    by_cases h : a = b
    · subst b
      simp
    · simp [h, sub_ne_zero.mpr h]
  · rw [gram_mixed e, ite_eq_right (fun h => e (congrArg Prod.fst h))]

/- BH(2p,2p) in rows; gram is literally the (i,k) entry of HH*. -/
theorem inversion_BH (p : ℕ) [Fact p.Prime] :
    Fintype.card (Axis p) = 2*p ∧
    (∀ i c, seed p i c * conj (seed p i c) = 1) ∧
    (∀ i c, (seed p i c)^(2*p) = 1) ∧
    (∀ i k : Axis p, gram i k = if i = k then ((2*p : ℕ) : ℂ) else 0) :=
  ⟨by simp [Axis, ZMod.card], entry_size, entry_power, seed_gram⟩

end BHT10.Fourier
