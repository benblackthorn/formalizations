module

public import ConductorDescent.Interval.Small.Eight.Signed

/-!
# The signed mass of each triangle is minus one modulo three
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}


variable {v : Fin 8 → Bool × Bool} {L : Fin 8 → ℂ} {D : Fin 3 → ℂ}

theorem sign_three (x y z : Bool × Bool) (a : x ≠ (false,false)) (b : y ≠ (false,false))
    (c : z ≠ (false,false)) (sep : x ≠ y ∧ x ≠ z ∧ y ≠ z) :
    sign x + sign y + sign z = -1 :=
  (by decide : ∀ x y z : Bool × Bool, x ≠ (false,false) → y ≠ (false,false) →
    z ≠ (false,false) → (x ≠ y ∧ x ≠ z ∧ y ≠ z) → sign x + sign y + sign z = -1)
    x y z a b c sep

theorem Spread.mass (h : Spread v) (f : Fin 3 → ZMod 3) :
    ∑ i, sign (v i) * f (part i) = -∑ j, f j := by
  obtain ⟨a,b,u,w,nz⟩ := h
  have first : sign (v 0) + sign (v 1) = -1 := by rw [a,b]; decide
  have second := sign_three _ _ _ (nz 2 (by decide)) (nz 3 (by decide)) (nz 4 (by decide)) u
  have third := sign_three _ _ _ (nz 5 (by decide)) (nz 6 (by decide)) (nz 7 (by decide)) w
  rw [Fin.sum_univ_eight,Fin.sum_univ_three]
  change sign (v 0) * f 0 + sign (v 1) * f 0 + sign (v 2) * f 1 + sign (v 3) * f 1 +
    sign (v 4) * f 1 + sign (v 5) * f 2 + sign (v 6) * f 2 + sign (v 7) * f 2 = _
  linear_combination f 0 * first + f 1 * second + f 2 * third

theorem Spread.double (h : Spread v) (f : Fin 3 → Fin 3 → ZMod 3) :
    ∑ i, ∑ j, sign (v i) * sign (v j) * f (part i) (part j) = ∑ a, ∑ b, f a b := by
  simp_rw [mul_assoc,← mul_sum,h.mass]
  simp_rw [mul_neg,sum_neg_distrib,h.mass (fun i => ∑ b, f i b),neg_neg]

theorem count_edges (D : Fin 3 → ℂ) (d : ℂ) :
    ((Triangles.edges D d).card : ZMod 3) =
      ∑ a, ∑ b, (if D a / D b = d then (1 : ZMod 3) else 0) := by
  rw [Triangles.edges,card_filter,Fintype.sum_prod_type]
  simp [Nat.cast_sum]

theorem Spread.count (h : Spread v) (values : ∀ i, L i ^ 3 = D (part i)) (nz : z ≠ 0) :
    test v L (probe z 1) = (Triangles.edges D (z ^ 3)).card := by
  simp only [test,one_probe nz,div_pow,values,count_edges]
  exact h.double (fun a b => if D a / D b = z ^ 3 then 1 else 0)

end ConductorDescent.Interval.Small.EightSites
