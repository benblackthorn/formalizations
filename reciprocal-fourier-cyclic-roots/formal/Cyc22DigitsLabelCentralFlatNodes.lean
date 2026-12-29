module

public import Cyc22DigitsLabelCentralFlatTail
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Div

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Lagrange nodal polynomial on the given residues. -/
@[expose] def nodesAt (S : Keys) : Polynomial F := Lagrange.nodal S id

theorem node_value {S : Keys} {x : F} (hx : x ∈ S) : (nodesAt S).eval x = 0 :=
  Lagrange.eval_nodal_at_node (v := id) hx

/-- Factor every distinct overlapped key, not a chosen subset.
Only a difference of two distinct keys is cancelled. -/
theorem nodes_divide {S : Keys} {P : Polynomial F} (h : ∀ x ∈ S, P.eval x = 0) :
    nodesAt S ∣ P := by
  induction S using Finset.induction_on generalizing P with
  | empty =>
    rw [nodesAt,Lagrange.nodal_empty]
    exact one_dvd _
  | @insert a S ha ih =>
    have hd : Polynomial.X - Polynomial.C a ∣ P :=
      Polynomial.dvd_iff_isRoot.mpr (h a (Finset.mem_insert_self a S))
    obtain ⟨Q,hQ⟩ := hd
    have hR : ∀ x ∈ S, Q.eval x = 0 := by
      intro x hx
      have hz := h x (Finset.mem_insert.mpr (.inr hx))
      rw [hQ,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,
        Polynomial.eval_C] at hz
      have hne : x ≠ a := fun hxa => ha (hxa ▸ hx)
      exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)
    rw [nodesAt,Lagrange.nodal_insert_eq_nodal ha,hQ]
    exact mul_dvd_mul_left _ (ih hR)

theorem node_product_degree {P : Polynomial F} {a : ℕ}
    (h : P.degree < (a : WithBot ℕ)) (S : Keys) :
    (P * nodesAt S).degree < ((a+S.card : ℕ) : WithBot ℕ) := by
  by_cases hp : P = 0
  · rw [hp,zero_mul,Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  have hn : nodesAt S ≠ 0 := Lagrange.nodal_ne_zero
  rw [Polynomial.degree_eq_natDegree hp] at h
  rw [Polynomial.degree_eq_natDegree (mul_ne_zero hp hn),
    Polynomial.natDegree_mul hp hn,nodesAt,Lagrange.natDegree_nodal]
  have hk : P.natDegree < a := WithBot.coe_lt_coe.mp h
  exact WithBot.coe_lt_coe.mpr (Nat.add_lt_add_right hk _)

theorem node_quotient {P : Polynomial F} {b : ℕ} {S : Keys}
    (h : P.degree < (b : WithBot ℕ)) (hn : P ≠ 0)
    (hz : ∀ x ∈ S, P.eval x = 0) :
    ∃ R : Polynomial F, P = nodesAt S * R ∧ R ≠ 0 ∧
      R.degree < ((b-S.card : ℕ) : WithBot ℕ) := by
  obtain ⟨R,he⟩ := nodes_divide hz
  have hr : R ≠ 0 := by
    intro ht
    rw [ht,mul_zero] at he
    exact hn he
  have hs : nodesAt S ≠ 0 := Lagrange.nodal_ne_zero
  refine ⟨R,he,hr,?_⟩
  rw [Polynomial.degree_eq_natDegree hn,he,
    Polynomial.natDegree_mul hs hr,nodesAt,Lagrange.natDegree_nodal] at h
  rw [Polynomial.degree_eq_natDegree hr]
  have hk : S.card + R.natDegree < b := WithBot.coe_lt_coe.mp h
  exact WithBot.coe_lt_coe.mpr (show R.natDegree < b-S.card by omega)

/-- Product of nodal values on the intersection and the omitted residues. -/
@[expose] def weightsAt (C D : Keys) (x : F) : F :=
  (nodesAt (C ∩ D)).eval x * (nodesAt ((C ∪ D)ᶜ)).eval x

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
