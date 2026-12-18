module

public import ConductorDescent.Interval.HighProject
import ConductorDescent.Interval.HighFold
import ConductorDescent.Interval.HighChecks

/-!
# No higher digit in a single row

Once the labels of one row are all zero, the congruences at a
higher digit apply to the remaining row alone. Successive bisections
then force that row to be constant as well.
-/

public section

namespace ConductorDescent.Interval.High

open ConductorDescent.Interval.Dyadic

open Finset Digits

universe u

variable {p : ℕ} [NeZero p] {G : Type u} [Fintype G] [Group G] {A : G → Fin p}

omit [Group G] in
private theorem exchange {i j k : Fin p} (h : Inventory A i j k) :
    Inventory A j i k ∧ Inventory A i k j := by
  constructor <;> intro s <;> rw [h] <;> omega

omit [Group G] in
private theorem order {i j k : Fin p} (h : Inventory A i j k) :
    ∃ x y z, x ≤ y ∧ y ≤ z ∧ Inventory A x y z := by
  have last {a b c : Fin p} (e : Inventory A a b c) (ab : a ≤ b) :
      ∃ x y z, x ≤ y ∧ y ≤ z ∧ Inventory A x y z := by
    rcases le_total b c with bc | cb
    · exact ⟨a,b,c,ab,bc,e⟩
    rcases le_total a c with ac | ca
    · exact ⟨a,c,b,ac,cb,(exchange e).2⟩
    exact ⟨c,a,b,ca,ab,(exchange (exchange e).2).1⟩
  rcases le_total i j with ij | ji
  · exact last h ij
  exact last (exchange h).1 ji

/-- At order sixteen with p = 5 or 7, a nonconstant higher digit in a positive row
has some nonzero difference whose multiplicity at some lag is not divisible by five. -/
theorem exclude (allowed : p = 5 ∨ p = 7) (n : Fintype.card G = 16) {i j k : Fin p}
    (h : Inventory A i j k) (rule : Rule A) (few : (sites A 0).card < Fintype.card G) :
    False := by
  obtain ⟨x,y,z,a,b,inv⟩ := order h
  have pos : 0 < z.val := by
    by_contra! e
    have x0 : x = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    have y0 : y = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    have z0 : z = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    rw [inv] at few
    simp [x0,y0,z0,n] at few
  obtain ⟨Q,_,_,π,onto,q⟩ := quotient n
  obtain ⟨l,r,c,P⟩ := points q
  have size : population π univ 1 = 4 := by
    have eq := card_quotient onto
    rw [n,q] at eq
    omega
  exact reject (checked allowed a b pos z.isLt) (inv.chart allowed P onto size)
    (rule.half allowed π P) (rule.fibres allowed π P)

end ConductorDescent.Interval.High
