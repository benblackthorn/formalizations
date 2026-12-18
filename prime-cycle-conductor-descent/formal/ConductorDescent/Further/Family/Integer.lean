module

public import ConductorDescent.Statements.ComparisonMatrices
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring

/-!
# Keeping the torsion part of a residue vector

For Mx = Ly and a torsion exponent d, take an integer preimage Mz = dy.
Writing g = gcd(d,L), the vector (d/g)x − (L/g)z is in the kernel. Scale it
by an inverse of d/g modulo L/g to match every coordinate of x modulo L/g.
-/

public section

namespace ConductorDescent.Further.Family

variable {h n L d : ℕ} [NeZero h]

theorem lift_in_matrix (M : Comparisons h n) (smith : IsSmithExponent M d)
    (pos : 0 < L) (x : Bool → Fin h → ℤ) (mark : ∀ b, x b 0 = 0)
    (match₀ : ∀ i, (L : ℤ) ∣ incidenceValue x (M i).1 - incidenceValue x (M i).2) :
    ∃ w : Bool → Fin h → ℤ, (∀ b, w b 0 = 0) ∧
      (∀ b j, ((L / d.gcd L : ℕ) : ℤ) ∣ x b j - w b j) ∧
      ∀ i, incidenceValue w (M i).1 = incidenceValue w (M i).2 := by
  choose y hxy using match₀
  obtain ⟨z, hz, hzy⟩ := smith.2.1 y ⟨L, pos, x, mark, hxy⟩
  let g := d.gcd L
  let b := d / g
  let t := L / g
  let a := b.gcdA t
  have posg : 0 < g := Nat.gcd_pos_of_pos_right _ pos
  have cop : b.Coprime t := Nat.coprime_div_gcd_div_gcd posg
  have inv : 1 = (b : ℤ) * a + t * b.gcdB t := by
    simpa only [cop.gcd_eq_one, Int.natCast_one] using Nat.gcd_eq_gcd_ab b t
  have ratio : (b : ℤ) * L = t * (d : ℤ) := by
    have hb : b * g = d := Nat.div_mul_cancel (Nat.gcd_dvd_left d L)
    have ht : t * g = L := Nat.div_mul_cancel (Nat.gcd_dvd_right d L)
    exact_mod_cast (show b * L = t * d by rw [← ht, ← hb]; ring)
  let w := fun i j => a * ((b : ℤ) * x i j - t * z i j)
  refine ⟨w, fun i => by simp [w, mark, hz], ?_, ?_⟩
  · intro i j
    refine ⟨b.gcdB t * x i j + a * z i j, ?_⟩
    change x i j - w i j = (t : ℤ) * _
    dsimp only [w]
    calc
      _ = ((b : ℤ) * a + t * b.gcdB t) * x i j - a * ((b : ℤ) * x i j - t * z i j) := by
        rw [← inv, one_mul]
      _ = _ := by ring
  · intro i
    let e := (M i).1
    let f := (M i).2
    calc
      _ = incidenceValue w f + a * ((b : ℤ) * (incidenceValue x e - incidenceValue x f) -
          t * (incidenceValue z e - incidenceValue z f)) := by
            dsimp only [incidenceValue, w, e, f]
            ring
      _ = _ := by
        dsimp only [e, f]
        rw [hxy i, hzy i, ← mul_assoc (b : ℤ), ratio, mul_assoc, sub_self, mul_zero, add_zero]

end ConductorDescent.Further.Family
