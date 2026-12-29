module

public import Cyc22ReverseOverlapReduction

/-! Degree two in a four-column determinant, without expanding the permutations. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Polynomial

attribute [local instance] primeFact

private def ShiftedLow (P : F[X]) (a b : F) : Prop :=
  P.coeff 0 = a ∧ P.coeff 1 = 0 ∧ P.coeff 2 = b

private theorem shifted_mul {P Q : F[X]} {a b c d : F}
    (h : ShiftedLow P a b) (g : ShiftedLow Q c d) :
    ShiftedLow (P * Q) (a*c) (b*c + a*d) := by
  have z : Finset.antidiagonal (0 : ℕ) = {(0,0)} := by decide
  have o : Finset.antidiagonal (1 : ℕ) = {(1,0),(0,1)} := by decide
  have t : Finset.antidiagonal (2 : ℕ) = {(2,0),(1,1),(0,2)} := by decide
  have h1 : (1,0) ∉ ({(0,1)} : Finset (ℕ × ℕ)) := by decide
  have h2 : (2,0) ∉ ({(1,1),(0,2)} : Finset (ℕ × ℕ)) := by decide
  have h3 : (1,1) ∉ ({(0,2)} : Finset (ℕ × ℕ)) := by decide
  refine ⟨?_,?_,?_⟩ <;>
    simp only [coeff_mul,z,o,t,Finset.sum_insert h1,Finset.sum_insert h2,
      Finset.sum_insert h3,Finset.sum_singleton,h.1,h.2.1,h.2.2,g.1,g.2.1,g.2.2,
      zero_mul,mul_zero,zero_add,add_zero]

private noncomputable def lowCut (n : ℕ) : F[X] →+ F where
  toFun P := P.coeff n
  map_zero' := by simp
  map_add' := by intro P Q; rw [coeff_add]

private theorem coeff_signed (ε : ℤˣ) (P : F[X]) (n : ℕ) :
    (ε • P).coeff n = ε • P.coeff n := by
  change lowCut n ((ε : ℤ) • P) = (ε : ℤ) • lowCut n P
  rw [map_zsmul]

private theorem shifted_signed {P : F[X]} {a b : F} (ε : ℤˣ)
    (h : ShiftedLow P a b) : ShiftedLow (ε • P) (ε • a) (ε • b) := by
  refine ⟨?_,?_,?_⟩ <;> rw [coeff_signed] <;> simp only [h.1,h.2.1,h.2.2,smul_zero]

private theorem shifted_sum {I : Type} [Fintype I] {P : I → F[X]} {a b : I → F}
    (h : ∀ i, ShiftedLow (P i) (a i) (b i)) :
    ShiftedLow (∑ i, P i) (∑ i, a i) (∑ i, b i) := by
  have hs (n : ℕ) : (∑ i, P i).coeff n = ∑ i, (P i).coeff n := by
    change lowCut n (∑ i, P i) = ∑ i, lowCut n (P i)
    rw [map_sum]
  refine ⟨?_,?_,?_⟩ <;> rw [hs]
  · exact Finset.sum_congr rfl fun i _ => (h i).1
  · exact Finset.sum_eq_zero fun i _ => (h i).2.1
  exact Finset.sum_congr rfl fun i _ => (h i).2.2

private theorem four_terms {A : Type} [CommMonoid A] (f : Fin 4 → A) :
    (∏ i, f i) = f 0 * (f 1 * (f 2 * f 3)) := by
  have h : (Finset.univ : Finset (Fin 4)) = {0,1,2,3} := by decide
  have h0 : (0 : Fin 4) ∉ ({1,2,3} : Finset (Fin 4)) := by decide
  have h1 : (1 : Fin 4) ∉ ({2,3} : Finset (Fin 4)) := by decide
  have h2 : (2 : Fin 4) ∉ ({3} : Finset (Fin 4)) := by decide
  rw [h,Finset.prod_insert h0,Finset.prod_insert h1,Finset.prod_insert h2,
    Finset.prod_singleton]

private theorem shifted_word {Q : Matrix (Fin 4) (Fin 4) F[X]}
    {B W : Matrix (Fin 4) (Fin 4) F}
    (h : ∀ i j, ShiftedLow (Q i j) (B i j) (W i j))
    (w0 : ∀ i, W i 0 = 0) (w1 : ∀ i, W i 1 = 0) (σ : Equiv.Perm (Fin 4)) :
    ShiftedLow (∏ i, Q (σ i) i) (∏ i, B (σ i) i)
      ((∏ i, B.updateCol 2 (fun j => W j 2) (σ i) i) +
        (∏ i, B.updateCol 3 (fun j => W j 3) (σ i) i)) := by
  have hp := shifted_mul (h (σ 0) 0)
    (shifted_mul (h (σ 1) 1) (shifted_mul (h (σ 2) 2) (h (σ 3) 3)))
  simp only [w0,w1,zero_mul,zero_add,mul_add] at hp
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  simp only [four_terms,Matrix.updateCol_apply,ite_true,ite_eq_right h02,ite_eq_right h03,
    ite_eq_right h12,ite_eq_right h13,ite_eq_right h23,ite_eq_right h23.symm]
  exact hp

theorem det_low {Q : Matrix (Fin 4) (Fin 4) F[X]} {B W : Matrix (Fin 4) (Fin 4) F}
    (h0 : ∀ i j, (Q i j).coeff 0 = B i j)
    (h1 : ∀ i j, (Q i j).coeff 1 = 0)
    (h2 : ∀ i j, (Q i j).coeff 2 = W i j)
    (w0 : ∀ i, W i 0 = 0) (w1 : ∀ i, W i 1 = 0) :
    Q.det.coeff 0 = B.det ∧ Q.det.coeff 1 = 0 ∧
    Q.det.coeff 2 = (B.updateCol 2 (fun i => W i 2)).det +
      (B.updateCol 3 (fun i => W i 3)).det := by
  have h (i j : Fin 4) : ShiftedLow (Q i j) (B i j) (W i j) :=
    ⟨h0 i j,h1 i j,h2 i j⟩
  change ShiftedLow Q.det B.det
    ((B.updateCol 2 (fun i => W i 2)).det + (B.updateCol 3 (fun i => W i 3)).det)
  simp only [Matrix.det_apply,← Finset.sum_add_distrib]
  apply shifted_sum
  intro σ
  rw [← smul_add]
  exact shifted_signed _ (shifted_word h w0 w1 σ)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
