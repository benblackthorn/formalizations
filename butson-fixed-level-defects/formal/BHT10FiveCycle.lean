module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

public section

/-! The last centered-profile step for the signed order-ten comparator.
Top row a and bottom row c are the original keys. The mixed centers
are 2*c-a and 2*a-c; the ±1 fibre has offsets ±3 and ±2 in
the second panel. As ±3 = ∓2, the signed operator is S1 - S2.
The profile identity and centering are inputs, not rank assertions. -/
namespace BHT10.OrderTen.FiveCycle

local notation "Key" => (ZMod 5)

/-- On a five-cycle, subtract the sum at distance two from the sum at distance one. -/
@[expose] def K (f : Key → ℚ) (x : Key) : ℚ :=
  (f (x + 1) + f (x - 1)) - (f (x + 2) + f (x - 2))

private theorem cells : ∀ x : Key,
    (Finset.univ : Finset Key) = {x, x+1, x-1, x+2, x-2} ∧
    x ∉ ({x+1, x-1, x+2, x-2} : Finset Key) ∧
    x+1 ∉ ({x-1, x+2, x-2} : Finset Key) ∧
    x-1 ∉ ({x+2, x-2} : Finset Key) ∧
    x+2 ∉ ({x-2} : Finset Key) := by decide

private theorem total (f : Key → ℚ) (x : Key) :
    (∑ i : Key, f i) = f x + (f (x+1) + (f (x-1) + (f (x+2) + f (x-2)))) := by
  obtain ⟨hu, h₀, h₁, h₂, h₃⟩ := cells x
  rw [hu, Finset.sum_insert h₀, Finset.sum_insert h₁, Finset.sum_insert h₂,
    Finset.sum_insert h₃, Finset.sum_singleton]

private theorem offsets : ∀ x : Key,
    x+1+1 = x+2 ∧ x+1-1 = x ∧ x+1+2 = x-2 ∧ x+1-2 = x-1 ∧
    x-1+1 = x ∧ x-1-1 = x-2 ∧ x-1+2 = x+1 ∧ x-1-2 = x+2 ∧
    x+2+1 = x-2 ∧ x+2-1 = x+1 ∧ x+2+2 = x-1 ∧ x+2-2 = x ∧
    x-2+1 = x-1 ∧ x-2-1 = x+2 ∧ x-2+2 = x ∧ x-2-2 = x+1 := by decide

theorem square (f : Key → ℚ) (x : Key) :
    K (K f) x = 5 * f x - ∑ i : Key, f i := by
  obtain ⟨a,b,c,d,e,g,h,i,j,k,l,m,n,o,p,q⟩ := offsets x
  rw [total f x]
  simp only [K, a,b,c,d,e,g,h,i,j,k,l,m,n,o,p,q]
  ring

theorem centered_of_constant (f : Key → ℚ) (hf : (∑ i : Key, f i) = 0)
    (z : ℚ) (hz : ∀ x : Key, K f x = z) : f = 0 := by
  funext x
  have h : K (K f) x = 0 := by
    change (K f (x+1) + K f (x-1)) - (K f (x+2) + K f (x-2)) = 0
    simp only [hz, sub_self]
  rw [square, hf, sub_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

theorem mixed_zero (L₀ L₁ : Key → ℚ)
    (h₀ : (∑ i : Key, L₀ i) = 0) (h₁ : (∑ i : Key, L₁ i) = 0)
    (h : ∀ a c : Key, K L₀ (2*c) = K L₁ (-a)) :
    L₀ = 0 ∧ L₁ = 0 := by
  constructor
  · refine centered_of_constant L₀ h₀ (K L₁ 0) ?_
    intro x
    have hm : (2 : Key) * (3*x) = x := by
      rw [← mul_assoc, show (2 : Key) * 3 = 1 by decide, one_mul]
    simpa only [hm, neg_zero] using h 0 (3*x)
  · refine centered_of_constant L₁ h₁ (K L₀ 0) ?_
    intro x
    simpa only [neg_neg, mul_zero] using (h (-x) 0).symm

end BHT10.OrderTen.FiveCycle
