module

public import ConductorDescent.Interval.Small.Eleven.Labels

/-!
# Three factors with product one force the inverse cosets to have order dividing three
-/

public section

namespace ConductorDescent.Interval.Small.ElevenSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}


theorem powers (pp : p.Prime) (eq : X = cycleBag p a + cycleBag p b)
    (hz : z ∈ X) : z ^ p = a ^ p ∨ z ^ p = b ^ p := by
  rw [eq] at hz
  exact (Multiset.mem_add.mp hz).imp (cycle_power pp) (cycle_power pp)

theorem alternatives (ho : Odd k) (pp : p.Prime)
    (eq : X = cycleBag p a + cycleBag p b) (closed : ∀ x ∈ X, x⁻¹ ∈ X)
    (legal : AllLetters k X) (hz : z ∈ X) (ne : z ^ p ≠ 1)
    {x : ℂ} (hx : x ∈ X) : x ^ p = z ^ p ∨ x ^ p = (z ^ p)⁻¹ := by
  have u := powers pp eq hz
  have v := powers pp eq (closed _ hz)
  rw [inv_pow] at v
  have w := powers pp eq hx
  have s := opposite ho (letter_pow (legal _ hz)) ne
  grind

theorem cube (nz : z ≠ 0) (ha : a = z ∨ a = z⁻¹)
    (hb : b = z ∨ b = z⁻¹) (hc : c = z ∨ c = z⁻¹)
    (product : a*b*c = 1) : z ^ 3 = 1 := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc
  all_goals rw [ha,hb,hc] at product
  all_goals first
    | simpa only [pow_succ,pow_zero,one_mul,inv_mul_cancel₀ nz,mul_inv_cancel₀ nz,
        mul_inv_cancel_right₀ nz,inv_eq_one] using product
    | (field_simp at product; first | exact product.symm |
        (rw [show z = 1 by grind]; simp))

theorem equal_order (ho : Odd k) (pp : p.Prime)
    (eq : X = cycleBag p a + cycleBag p b) (closed : ∀ x ∈ X, x⁻¹ ∈ X)
    (legal : AllLetters k X) (hit : ∃ i ∈ X, ∃ j ∈ X, ∃ l ∈ X, i*j*l = 1)
    (hz : z ∈ X) : z ^ (p*3) = 1 := by
  rw [pow_mul]
  by_cases ne : z ^ p = 1
  · rw [ne,one_pow]
  obtain ⟨i,hi,j,hj,l,hl,sum⟩ := hit
  have both := fun x hx => alternatives ho pp eq closed legal hz ne (x := x) hx
  apply cube (pow_ne_zero p (letter_ne_zero ho.pos.ne' (legal _ hz))) (both i hi)
    (both j hj) (both l hl)
  rw [← mul_pow,← mul_pow,sum,one_pow]

end ConductorDescent.Interval.Small.ElevenSites
