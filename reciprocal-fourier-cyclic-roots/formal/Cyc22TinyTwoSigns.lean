module

public import Cyc22TinyTwoLift

public section

namespace Cyc22Tiny11.TwoHits
open scoped BigOperators Classical

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- It suffices that the normalized positive-frequency mask genuinely splits
    the ten nonzero keys. Its exact cardinality is not used here. -/
@[expose] def SplitMask (p : F → Bool) : Prop :=
  ∃ i j : F, i ≠ 0 ∧ j ≠ 0 ∧ p i ≠ p j

private def Fixed (p : F → Bool) (r : F) : Prop := ∀ t : F, p (r*t) = p t

variable {p : F → Bool} {r : F}

private theorem iter (rot : Fixed p r) (n : ℕ) : Fixed p (r^n) := by
  intro t
  induction n with
  | zero => rw [pow_zero,one_mul]
  | succ n ih => rw [pow_succ',mul_assoc,rot (r^n*t),ih]

private theorem reach_three (rot : Fixed p r) (nz : r ≠ 0) (one : r ≠ 1)
    (neg : r ≠ -1) : Fixed p 3 := by
  have gen : ∀ x : F, x ≠ 0 → x ≠ 1 → x ≠ -1 → ∃ i : Fin 10, x^i.val = 3 := by decide
  obtain ⟨i,h⟩ := gen r nz one neg
  rw [← h]
  exact iter rot i.val

private theorem fifth (split : SplitMask p) (three : Fixed p 3)
    (rot : Fixed p r) (nz : r ≠ 0) : r^5 = 1 := by
  have power5 : ∀ x : F, x ≠ 0 → x^5 = 1 ∨ x^5 = -1 := by decide
  rcases power5 r nz with yes | neg
  · exact yes
  have flip := iter rot 5
  rw [neg] at flip
  have all : ∀ t : F, t ≠ 0 → ∃ i : Fin 5, t = 3^i.val ∨ t = -(3^i.val) := by decide
  have constant (t : F) (ht : t ≠ 0) : p t = p 1 := by
    obtain ⟨i,hi⟩ := all t ht
    have step := iter three i.val 1
    rw [mul_one] at step
    rcases hi with pos | neg'
    · rw [pos,step]
    · rw [neg',show -(3^i.val) = (-1 : F)*3^i.val by ring,flip (3^i.val),step]
  obtain ⟨i,j,hi,hj,ne⟩ := split
  exact False.elim (ne ((constant i hi).trans (constant j hj).symm))

theorem key_signs (split : SplitMask p) {x y z : F}
    (nx : x ≠ 0) (ny : y ≠ 0) (nz : z ≠ 0)
    (xy : x ≠ y) (zy : z ≠ y) (xz : x ≠ z)
    (same : ∀ t : F, p (x*t) = p (y*t)) (other : ∀ t : F, p (z*t) = p (y*t)) :
    x^5 = y^5 ∧ z^5 = y^5 := by
  have cancel (v : F) : (v*y⁻¹)*y = v := by rw [mul_assoc,inv_mul_cancel₀ ny,mul_one]
  have rot (v : F) (h : ∀ t : F, p (v*t) = p (y*t)) : Fixed p (v*y⁻¹) := by
    intro t
    have hit := h (y⁻¹*t)
    rw [← mul_assoc y,mul_inv_cancel₀ ny,one_mul] at hit
    rw [mul_assoc]
    exact hit
  have one (v : F) (ne : v ≠ y) : v*y⁻¹ ≠ 1 := by
    intro bad
    apply ne
    exact (cancel v).symm.trans (by rw [bad,one_mul])
  have rx := rot x same
  have rz := rot z other
  have ux := mul_ne_zero nx (inv_ne_zero ny)
  have uz := mul_ne_zero nz (inv_ne_zero ny)
  have three : Fixed p 3 := by
    by_cases h : x*y⁻¹ = -1
    · apply reach_three rz uz (one z zy)
      intro h'
      apply xz
      calc
        x = (x*y⁻¹)*y := (cancel x).symm
        _ = (z*y⁻¹)*y := by rw [h,h']
        _ = z := cancel z
    exact reach_three rx ux (one x xy) h
  have lift (v : F) (hv : (v*y⁻¹)^5 = 1) : v^5 = y^5 := by
    calc
      v^5 = ((v*y⁻¹)*y)^5 := by rw [cancel v]
      _ = y^5 := by rw [mul_pow,hv,one_mul]
  exact ⟨lift x (fifth split three rx ux),lift z (fifth split three rz uz)⟩

end Cyc22Tiny11.TwoHits
