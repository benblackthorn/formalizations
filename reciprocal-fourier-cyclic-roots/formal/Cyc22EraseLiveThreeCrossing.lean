module

public import Cyc22EraseLiveThreeBlock

public section

/- Matching the two shared sites forces a signed crossing. A repeated
   difference of ±1 would put a missed site on a genuinely doubled site. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Parity
open scoped BigOperators Classical
open First (flat)
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

variable {r : Dyad} {a b c d L : Axis} {M : Finset Axis}

theorem aligned (ne : a ≠ b) (e : center r c d a = center r c d b) :
    r.1+r.2 = 1 := by
  have h : (a-b)*(1-(r.1+r.2)) = 0 := by
    calc
      _ = center r c d a - center r c d b := by unfold center; ring
      _ = 0 := by rw [e,sub_self]
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ne))).symm

theorem not_unit (d : Disjoint (Triple.pair P) (Triple.pair r)) (e : r.1+r.2=1) :
    gap r ≠ 1 ∧ gap r ≠ -1 := by
  have k : ∀ x y : Axis, x ≠ 0 → y ≠ 0 → x+y=1 → x-y ≠ 1 ∧ x-y ≠ -1 := by decide
  have z : (0:Axis) ∈ Triple.pair P := by simp [P,Triple.pair]
  apply k r.1 r.2 _ _ e
  · intro bad
    exact Finset.disjoint_left.mp d z (by simp [Triple.pair,bad])
  · intro bad
    exact Finset.disjoint_left.mp d z (by simp [Triple.pair,bad])

theorem direct_bad (lab : a ≠ b) (cd : c ≠ d) (nz : L ≠ 0)
    (u : associate (c-a) (c-b)) (v : associate (L*(d-a)) (L*(d-b))) : False := by
  have fixed (x : Axis) (h : associate (x-a) (x-b)) : 2*x = a+b := by
    rcases h with h|h
    · apply False.elim
      apply lab
      calc
        _ = x - (x-a) := by ring
        _ = b := by rw [h]; ring
    calc
      _ = (x-a) + (x-b) + (a+b) := by ring
      _ = _ := by rw [h]; ring
  have g : associate (d-a) (d-b) := by
    rcases v with h|h
    · exact Or.inl (mul_left_cancel₀ nz h)
    right
    apply mul_left_cancel₀ nz
    rw [mul_neg,h]
  exact cd (mul_left_cancel₀ (show (2:Axis) ≠ 0 by decide)
    ((fixed c u).trans (fixed d g).symm))

theorem cross_product (lab : a ≠ b) (n : L ≠ 1 ∧ L ≠ -1)
    (u : associate (c-a) (L*(d-b))) (v : associate (L*(d-a)) (c-b)) :
    (c-a)*(d-a) + (c-b)*(d-b) = 0 := by
  have h : b-a ≠ 0 := sub_ne_zero.mpr (Ne.symm lab)
  rcases u with u|u <;> rcases v with v|v
  · exfalso
    apply n.2
    apply mul_right_cancel₀ h
    calc
      _ = L*(d-a) - L*(d-b) := by ring
      _ = _ := by rw [v,← u]; ring
  · calc
      _ = (L*(d-a) + (c-b)) * (d-b) := by rw [u]; ring
      _ = 0 := by rw [v]; ring
  · calc
      _ = ((c-b) - L*(d-a)) * (d-b) := by rw [u]; ring
      _ = 0 := by rw [v]; ring
  exfalso
  apply n.1
  apply mul_right_cancel₀ h
  calc
    _ = L*(d-a) - L*(d-b) := by ring
    _ = -(c-b)+(c-a) := by rw [v,u]; ring
    _ = _ := by ring

theorem necessary_cross (h : flat (stroke P r (a,b,c) (a,b,d) M))
    (st : Separate (a,b,c)) (ss : Separate (a,b,d)) (cd : c ≠ d)
    (nr : r.1 ≠ r.2) (pq : Disjoint (Triple.pair P) (Triple.pair r)) :
    (c-a)*(d-a) + (c-b)*(d-b) = 0 := by
  have nz : gap r ≠ 0 := sub_ne_zero.mpr nr
  have x : c-a ≠ 0 := sub_ne_zero.mpr (Ne.symm st.2.1)
  have y : gap r*(d-a) ≠ 0 := mul_ne_zero nz (sub_ne_zero.mpr (Ne.symm ss.2.1))
  have e := binary h st cd
  unfold band at e
  obtain ⟨cen,a₁|a₂⟩ := origins x y e
  · exact (direct_bad st.1 cd nz a₁.1 a₁.2).elim
  exact cross_product st.1 (not_unit pq (aligned st.1 cen)) a₂.1 a₂.2

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Parity
end
