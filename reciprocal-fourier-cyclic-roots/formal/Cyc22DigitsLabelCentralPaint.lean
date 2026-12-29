module

public import Cyc22DigitsLabelCentralScalar
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.LinearAlgebra.Lagrange

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Digits.Center

open C22Incidence
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {C D E : Keys} {h a : F}

/-- On actual singletons, only the centre can have value zero. -/
structure Paint (C D : Keys) (h a : F) : Prop where
  unit : a ≠ 0
  pos : ∀ x ∈ C, x ∉ D → (x-h)^5 ≠ a^5
  neg : ∀ x ∈ D, x ∉ C → (x-h)^5 = a^5

theorem no_sixth (hc : E.card = 5) (hh : ∀ x ∈ E, (x-h)^5 = a^5)
    {y : F} (hy : y ∉ E) : (y-h)^5 ≠ a^5 := by
  intro he
  let p : Polynomial F := (Polynomial.X - Polynomial.C h)^5
  have hp : p.natDegree = 5 := by
    unfold p
    rw [Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,Nat.mul_one]
  have hw : (insert y E).card = 6 := by rw [Finset.card_insert_of_notMem hy,hc]
  have hq : p = Polynomial.C (a^5) := by
    apply Polynomial.eq_of_degrees_lt_of_eval_finset_eq (insert y E)
    · apply lt_of_le_of_lt Polynomial.degree_le_natDegree
      rw [hp,hw]
      exact WithBot.coe_lt_coe.mpr (by decide)
    · apply lt_of_le_of_lt Polynomial.degree_le_natDegree
      rw [Polynomial.natDegree_C,hw]
      exact WithBot.coe_lt_coe.mpr (by decide)
    · intro x hx
      simp only [p,Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
      rcases Finset.mem_insert.mp hx with rfl|ht
      · exact he
      · exact hh _ ht
  rw [hq,Polynomial.natDegree_C] at hp
  exact (by decide : (0 : ℕ) ≠ 5) hp

theorem paint_full (p : Pencil C D 8 3) (hf : C ∪ D = Finset.univ) (hc : D.card = 5) :
    ∃ h a, Paint C D h a ∧ h ∈ C ∧ h ∉ D := by
  obtain ⟨t,ht⟩ := full_four p hf hc
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (show 1 < D.card by omega)
  have hex : ∃ z ∈ D, z ≠ t := by
    by_cases he : x = t
    · exact ⟨y,hy,fun h => hxy (he.trans h.symm)⟩
    · exact ⟨x,hx,he⟩
  obtain ⟨z,hz,hn⟩ := hex
  have hk (w : F) (hw : w ∈ D) : (w-t)^5 = (z-t)^5 := by
    apply mul_left_cancel₀ (by decide : (24 : F) ≠ 0)
    simpa [quint] using quint_const hc ht hw hz
  have hne : t ∉ D := by
    intro hm
    have he := hk t hm
    rw [sub_self,zero_pow (by decide : 5 ≠ 0)] at he
    exact pow_ne_zero 5 (sub_ne_zero.mpr hn) he.symm
  have hm : t ∈ C ∪ D := hf.symm ▸ Finset.mem_univ t
  exact ⟨t,z-t,⟨sub_ne_zero.mpr hn,fun _ _ he => no_sixth hc hk he,fun w hw _ => hk w hw⟩,
    (Finset.mem_union.mp hm).resolve_right hne,hne⟩

end C22Digits.Center

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
