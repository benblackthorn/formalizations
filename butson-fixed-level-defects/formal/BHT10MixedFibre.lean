module

public import BHT10FiveCycle
import Mathlib.Tactic.Ring

public section

/-! Signed H5, with original row and column coordinates (bit,key).
The top and bottom row keys are a,c. The left sign product is -1;
the right is +1. A common row/column split below is the *post-centre*
conclusion, not automatic from a separate mean in each panel. -/
namespace BHT10.OrderTen.FiveCycle
local notation "Key" => (ZMod 5)
/-- Rational velocity array on the two blocks of five sites of the signed chirp matrix. -/
abbrev Velocity := (Bool × Key) → (Bool × Key) → ℚ

/-- Difference of an upper and a lower velocity row in a chosen column block. -/
@[expose] def rowDelta (X : Velocity) (a c : Key) (t : Bool) (b : Key) : ℚ :=
  X (false,a) (t,b) - X (true,c) (t,b)

/-- Signed exponent coefficient of a mixed row pair, right block minus left block. -/
@[expose] def signedCoeff (X : Velocity) (a c k : Key) : ℚ :=
  (∑ b : Key, if 3*(b-a)^2 - 4*(b-c)^2 = k then rowDelta X a c true b else 0) -
  (∑ b : Key, if (b-a)^2 - 2*(b-c)^2 = k then rowDelta X a c false b else 0)

/-- Four-block decomposition into row and column phases and two one-variable profiles. -/
structure Split (X : Velocity) (R C : Bool → Key → ℚ) (L₀ L₁ : Key → ℚ) : Prop where
  /-- The upper-left profile depends only on the sum of the two keys. -/
  tl : ∀ a b, X (false,a) (false,b) = R false a + C false b + L₀ (b+a)
  /-- The upper-right profile uses three times the column key minus the row key. -/
  tr : ∀ a b, X (false,a) (true,b) = R false a + C true b + L₀ (3*b-a)
  /-- The lower-left profile uses the column key plus three times the row key. -/
  bl : ∀ c b, X (true,c) (false,b) = R true c + C false b + L₁ (b+3*c)
  /-- The lower-right profile uses twice the column key minus three times the row key. -/
  br : ∀ c b, X (true,c) (true,b) = R true c + C true b + L₁ (2*b-3*c)

theorem left_phase (a c b : Key) :
    (b-a)^2 - 2*(b-c)^2 = 2*(a-c)^2 - (b-(2*c-a))^2 := by ring

theorem right_phase (a c b : Key) :
    3*(b-a)^2 - 4*(b-c)^2 = 2*(a-c)^2 - (b-(2*a-c))^2 := by
  calc
    3*(b-a)^2 - 4*(b-c)^2 = 12*(a-c)^2 - (b-(4*c-3*a))^2 := by ring
    _ = 2*(a-c)^2 - (b-(2*a-c))^2 := by
      rw [show (12 : Key) = 2 by decide, show (4 : Key) = -1 by decide,
        show (3 : Key) = -2 by decide]
      ring

private theorem point (f : Key → ℚ) (x : Key) :
    (∑ b : Key, if b = x then f b else 0) = f x := by
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ x)]
  · rw [ite_eq_left rfl]
  · intro b _ hb
    rw [ite_eq_right hb]

private theorem ends : ∀ m b : Key,
    (m+1 ≠ m-1) ∧ ((b-m)^2 = 1 ↔ b = m+1 ∨ b = m-1) := by decide

private theorem shell (f : Key → ℚ) (d m : Key) :
    (∑ b : Key, if d-(b-m)^2 = d-1 then f b else 0) = f (m+1) + f (m-1) := by
  rw [← point f (m+1), ← point f (m-1), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro b _
  obtain ⟨hne, he⟩ := ends m b
  have hit : d-(b-m)^2 = d-1 ↔ b = m+1 ∨ b = m-1 := by
    rw [← he]
    constructor
    · intro h
      calc
        (b-m)^2 = d-(d-(b-m)^2) := by ring
        _ = 1 := by rw [h]; ring
    · intro h
      rw [h]
  by_cases hp : b = m+1
  · have hn : b ≠ m-1 := fun h => hne (hp.symm.trans h)
    rw [ite_eq_left (hit.mpr (Or.inl hp)), ite_eq_left hp, ite_eq_right hn, add_zero]
  · by_cases hn : b = m-1
    · rw [ite_eq_left (hit.mpr (Or.inr hn)), ite_eq_right hp, ite_eq_left hn, zero_add]
    · have hm : d-(b-m)^2 ≠ d-1 := fun h => (hit.mp h).elim hp hn
      rw [ite_eq_right hm, ite_eq_right hp, ite_eq_right hn, add_zero]

private theorem places : ∀ a c : Key,
    (2*c-a+1)+a = 2*c+1 ∧ (2*c-a-1)+a = 2*c-1 ∧
    (2*c-a+1)+3*c = -a+1 ∧ (2*c-a-1)+3*c = -a-1 ∧
    3*(2*a-c+1)-a = 2*c-2 ∧ 3*(2*a-c-1)-a = 2*c+2 ∧
    2*(2*a-c+1)-3*c = -a+2 ∧ 2*(2*a-c-1)-3*c = -a-2 := by decide

theorem one_fibre {X : Velocity} {R C : Bool → Key → ℚ} {L₀ L₁ : Key → ℚ}
    (h : Split X R C L₀ L₁) (a c : Key) :
    signedCoeff X a c (2*(a-c)^2-1) = K L₁ (-a) - K L₀ (2*c) := by
  unfold signedCoeff
  simp only [right_phase, left_phase]
  rw [shell (rowDelta X a c true) (2*(a-c)^2) (2*a-c),
    shell (rowDelta X a c false) (2*(a-c)^2) (2*c-a)]
  obtain ⟨e₁,e₂,e₃,e₄,e₅,e₆,e₇,e₈⟩ := places a c
  simp only [K, rowDelta, h.tl, h.tr, h.bl, h.br, e₁,e₂,e₃,e₄,e₅,e₆,e₇,e₈]
  ring

theorem profiles_zero {X : Velocity} {R C : Bool → Key → ℚ} {L₀ L₁ : Key → ℚ}
    (h : Split X R C L₀ L₁)
    (h₀ : (∑ i : Key, L₀ i) = 0) (h₁ : (∑ i : Key, L₁ i) = 0)
    (hc : ∀ a c, signedCoeff X a c (2*(a-c)^2-1) = 0) :
    L₀ = 0 ∧ L₁ = 0 := by
  apply mixed_zero L₀ L₁ h₀ h₁
  intro a c
  have hdiff := hc a c
  rw [one_fibre h a c] at hdiff
  exact (sub_eq_zero.mp hdiff).symm

end BHT10.OrderTen.FiveCycle
