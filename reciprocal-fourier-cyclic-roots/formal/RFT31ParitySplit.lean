module

public import RFT31ParityStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Parity

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre Twin

variable {A B : Time → Time → ℂ} {x : Time → ℂ} {w : Time → ℂ}
  {d b c : Bool} {ω : ℂ} {q : Slots Time}

theorem baseZero : base 0 = 0 := by decide
theorem baseAdd : ∀ a b : R, base (a+b) = base a + base b := by decide
theorem altFlip (j : Time) : j+13+13 = j := by
  rw [add_assoc,show (13 : Time)+13 = 0 by decide,add_zero]

/-- Bijection between residue and parity pairs and the 26 time indices. -/
def pairSlots : R × Bool ≃ Time where
  toFun p := slot p.2 p.1
  invFun k := (res k,parity k)
  left_inv := by
    rintro ⟨i,t⟩
    exact (by decide : ∀ i : R, ∀ t : Bool, (res (slot t i),parity (slot t i)) = (i,t)) i t
  right_inv := by
    intro k
    exact (by decide : ∀ k : Time, slot (parity k) (res k) = k) k

theorem unpack (b : Bool) (i : R) :
    res (slot b i) = i ∧ parity (slot b i) = b :=
  Prod.mk.inj (pairSlots.left_inv (i,b))

theorem pack (k : Time) : slot (parity k) (res k) = k := pairSlots.right_inv k

theorem split {M : Type*} [AddCommMonoid M] (f : Time → M) :
    (∑ k, f k) = ∑ r : R, (f (base r) + f (alt r)) := by
  rw [← pairSlots.sum_comp f,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  simp [pairSlots,slot,add_comm]

theorem anchorParity : ∀ b : Bool, parity (anchor b) = b := by decide
theorem anchorRes : ∀ b : Bool, res (anchor b) = 0 := by decide
theorem slotZero : ∀ b : Bool, slot b 0 = anchor b := by decide

theorem cutMem (k : Time) (b c : Bool) :
    k ∈ cut b c ↔ parity k = if res k = 0 then c else b := by
  rw [cut,Finset.mem_filter,and_iff_right (Finset.mem_univ k)]

theorem cutSlot (k : Time) (b : Bool) : k ∈ cut b b ↔ parity k = b := by
  rw [cutMem,ite_self]

theorem trap (b : Bool) (k : Time) (hp : parity k = b) :
    k ∈ cut b (!b) ↔ k ≠ anchor b := by
  rw [cutMem]
  exact (by decide :
    ∀ b : Bool, ∀ k : Time, parity k = b →
      (parity k = (if res k = 0 then !b else b) ↔ k ≠ anchor b)) b k hp

theorem splitCard (T : Finset Time) :
    T.card = ∑ r : R,
      ((if base r ∈ T then 1 else 0) + (if alt r ∈ T then 1 else 0)) := by
  classical
  rw [← split (fun i => if i ∈ T then (1 : ℕ) else 0)]
  simp

theorem cutSize (b c : Bool) : (cut b c).card = 13 := by
  rw [splitCard]
  have h (i : R) :
      ((if base i ∈ cut b c then (1 : ℕ) else 0) +
        (if alt i ∈ cut b c then 1 else 0)) = 1 := by
    change ((if slot false i ∈ cut b c then (1 : ℕ) else 0) +
      (if slot true i ∈ cut b c then 1 else 0)) = 1
    simp only [cutMem,(unpack false i).1,(unpack false i).2,
      (unpack true i).1,(unpack true i).2]
    cases (if i = 0 then c else b) <;> decide
  simp only [h,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one]
  exact ZMod.card 13

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Parity
