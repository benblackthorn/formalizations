module

public import Cyc22RestCubicFibres

/-! The common pair uses both signs; its short polynomial is live elsewhere. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Seed
open Legendre.Kary.Signed.C22PrimeNewton (BelowDegree bounded_roots)

attribute [local instance] primeFact

theorem triple_size {A B : Keys} (ha : A.card = 5) (hc : (A ∩ B).card = 2) :
    (A \ B).card = 3 := by
  have hu : (A \ B) ∪ (A ∩ B) = A := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    by_cases h : x ∈ B <;> simp [h]
  have hd : Disjoint (A \ B) (A ∩ B) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ => (Finset.mem_sdiff.mp h₁).2 (Finset.mem_inter.mp h₂).2
  have h := Finset.card_union_of_disjoint hd
  rw [hu, ha, hc] at h
  omega

theorem short_live {A B : Keys} {L M : Polynomial F}
    (hc : (A ∩ B).card = 2) (hm : BelowDegree M 3) (hne : M ≠ 0)
    (hp : ∀ i ∈ A, L.eval i+M.eval i=0) (hn : ∀ i ∈ B, L.eval i-M.eval i=0) :
    (∀ i ∈ A ∩ B, M.eval i = 0) ∧ (∀ i ∈ B \ A, M.eval i ≠ 0) := by
  have h (i : F) (hi : i ∈ A ∩ B) : M.eval i = 0 := by
    obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hi
    have hs : 2 * M.eval i = 0 := by
      calc
        _ = (L.eval i+M.eval i)-(L.eval i-M.eval i) := by ring
        _ = 0 := by rw [hp i ha, hn i hb, sub_self]
    exact (mul_eq_zero.mp hs).resolve_left (by decide : (2:F) ≠ 0)
  refine ⟨h, ?_⟩
  intro i hi hz
  have he : i ∉ A ∩ B :=
    fun h' => (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mp h').1
  have ht : 3 ≤ (insert i (A ∩ B)).card := by
    rw [Finset.card_insert_of_notMem he, hc]
  apply hne
  refine bounded_roots hm ht ?_
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hu
  · exact hz
  · exact h x hu

theorem low_bound {P : Polynomial F} {n : ℕ} (h : BelowDegree P (n+1)) :
    P.natDegree ≤ n := by
  rcases h with hp | hp
  · simp [hp]
  · exact Nat.le_of_lt_succ hp

/-- Monic cubic with three specified linear factors. -/
@[expose] noncomputable def tri (u v w : F) : Polynomial F :=
  (Polynomial.X-Polynomial.C u)*(Polynomial.X-Polynomial.C v)*(Polynomial.X-Polynomial.C w)

theorem tri_degree (u v w : F) : (tri u v w).natDegree ≤ 3 := by
  unfold tri
  have aux (P Q : Polynomial F) : (P*Q).natDegree ≤ P.natDegree + Q.natDegree := by
    apply Polynomial.natDegree_mul_le
  refine (aux _ _).trans ?_
  rw [Polynomial.natDegree_X_sub_C]
  exact Nat.add_le_add ((aux _ _).trans (by
    rw [Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C])) (Nat.le_refl 1)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top
