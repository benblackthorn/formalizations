module

public import ConductorDescent.Applications.CoverProducts

/-!
# The two possible short comparisons

Suppose two products cancel and their four factors, counted
with repetition, use at most six pentagons. Either both products
have weights one and two, or the two unit weights are opposite
two weights of two. In either case their joint support is small.
-/

public section

namespace ConductorDescent.NineMotion

open ThinProducts Finset

/-- A factor of weight `p` can be missing the correction. -/
structure Size (p n : ℕ) : Prop where
  pos : 0 < p
  lower : 5 * p ≤ n + 1
  upper : n ≤ 5 * p

/-- A product with the weights of both factors specified. -/
structure ProductSize (S T : Finset (ZMod 29)) (p q : ℕ) : Prop where
  first : Size p S.card
  second : Size q T.card
  complete : S.card = 5 * p ∨ T.card = 5 * q
  apart : Disjoint S T

/-- The alternatives for the four weights. -/
@[expose]
def Six (p q r s : ℕ) : Prop :=
  (p = 1 ∧ q = 1 ∧ r = 2 ∧ s = 2) ∨
  (p = 2 ∧ q = 2 ∧ r = 1 ∧ s = 1) ∨
  (p + q = 3 ∧ r + s = 3)

/-- These are comparisons of two uncoloured difference tables. -/
@[expose]
def ShortComparison : Prop :=
  ∃ (S T U V : Finset (ZMod 29)) (p q r s : ℕ),
    ProductSize S T p q ∧ ProductSize U V r s ∧ Six p q r s ∧
    5 * (differenceSet S T ∪ differenceSet U V).card ≤ S.card * T.card + U.card * V.card ∧
    ∀ d, 5 ∣ differenceCount S T d + differenceCount U V d

variable {S T U V : Finset (ZMod 29)} {p q r s : ℕ}

private theorem Size.short {n : ℕ} (h : Size p n) (hp : p ≤ 4) : Length n := by
  obtain ⟨_, _, _⟩ := h
  unfold Length
  omega

theorem joint_support (h : ∀ d, 5 ∣ differenceCount S T d + differenceCount U V d) :
    5 * (differenceSet S T ∪ differenceSet U V).card ≤
      S.card * T.card + U.card * V.card := by
  let D := differenceSet S T ∪ differenceSet U V
  have hh (d) (hd : d ∈ D) : 5 ≤ differenceCount S T d + differenceCount U V d := by
    apply Nat.le_of_dvd _ (h d)
    rcases mem_union.mp hd with hx | hx
    · exact Nat.add_pos_left (differenceCount_pos.mpr hx) _
    exact Nat.add_pos_right _ (differenceCount_pos.mpr hx)
  have he := sum_le_sum hh
  rw [sum_const, smul_eq_mul, mul_comm, sum_add_distrib,
    differenceCount_total subset_union_left, differenceCount_total subset_union_right] at he
  exact he

private theorem six_of_budget (ha : ProductSize S T p q) (hb : ProductSize U V r s)
    (h : ∀ d, 5 ∣ differenceCount S T d + differenceCount U V d)
    (hc : p + q + (r + s) ≤ 6) : Six p q r s := by
  have hp := ha.first.pos
  have hq := ha.second.pos
  have hr := hb.first.pos
  have hs := hb.second.pos
  have hx := ha.first.short (by omega)
  have hy := ha.second.short (by omega)
  have hz := hb.first.short (by omega)
  have hw := hb.second.short (by omega)
  have hu := ha.first.upper
  have hv := ha.second.upper
  have hi := hb.first.upper
  have hj := hb.second.upper
  by_cases h₁ : p + q = 2
  · obtain ⟨_, _⟩ := small hx hy hz hw h (by omega) (by omega)
    exact Or.inl ⟨by omega, by omega, by omega, by omega⟩
  by_cases h₂ : r + s = 2
  · have h' (d) : 5 ∣ differenceCount U V d + differenceCount S T d := by
      rw [add_comm]
      exact h d
    obtain ⟨_, _⟩ := small hz hw hx hy h' (by omega) (by omega)
    exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
  exact Or.inr (Or.inr ⟨by omega, by omega⟩)

/-- Outside the two short comparisons, two products cost at least seven pentagons. -/
theorem seven (hn : ¬ShortComparison) (ha : ProductSize S T p q)
    (hb : ProductSize U V r s)
    (h : ∀ d, 5 ∣ differenceCount S T d + differenceCount U V d) :
    7 ≤ p + q + (r + s) := by
  by_contra! hc
  exact hn ⟨S, T, U, V, p, q, r, s, ha, hb, six_of_budget ha hb h (by omega),
    joint_support h, h⟩

end ConductorDescent.NineMotion
