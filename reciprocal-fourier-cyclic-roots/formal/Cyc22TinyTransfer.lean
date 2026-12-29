module

public import Cyc22TinyPrimitive
import Mathlib.Tactic.Ring

public section

noncomputable section
namespace Cyc22Tiny11.Integral
open scoped BigOperators Classical

variable {I L K : Type} [Fintype I] [Field L] [Field K]

/-- A relation-preserving array, not a scalar ring map L → K. -/
structure Transfer (e : ℤ →+* L) (r : ℤ →+* K) (X : I → L) where
  /-- Target coordinate values in the integral specialization. -/
  Y : I → K
  live : Y ≠ 0
  respect : ∀ a, form e a X = 0 → form r a Y = 0

theorem extract (e : ℤ →+* L) (inj : Function.Injective e) (r : ℤ →+* K)
    (two : (2 : K) = 0) (X : I → L) (nx : X ≠ 0) : Nonempty (Transfer e r X) := by
  obtain ⟨z,hz,j,m,odd⟩ := primitive e inj X nx
  let Y (i : I) := r (z i)
  have live : Y ≠ 0 := by
    intro dead
    have hit : r (z j) = 0 := congrFun dead j
    have rt : r 2 = 0 := by
      rw [show (2 : ℤ) = 1+1 by decide,map_add,map_one,← two_mul,two,zero_mul]
    rw [odd,map_add,map_mul,rt,zero_mul,zero_add,map_one] at hit
    exact one_ne_zero hit
  refine ⟨⟨Y,live,?_⟩⟩
  intro a ha
  have eqn : (∑ i, a i * z i) = 0 := hz a ha
  have h := congrArg r eqn
  simpa only [form,Y,map_sum,map_mul,map_zero] using h

namespace Transfer

variable {e : ℤ →+* L} {r : ℤ →+* K} {X : I → L} (T : Transfer e r X)

/-- Representation of two values by the same integer coefficients before and after transfer. -/
@[expose] def Reads (x : L) (y : K) : Prop := ∃ a, form e a X = x ∧ form r a T.Y = y

theorem atom (i : I) : T.Reads (X i) (T.Y i) :=
  ⟨spike i,coordinate e X i,coordinate r T.Y i⟩

theorem origin : T.Reads 0 0 := by
  refine ⟨fun _ => 0,?_,?_⟩ <;> simp [form]

theorem equal_zero {x : L} {y : K} (readout : T.Reads x y) (h : x = 0) : y = 0 := by
  obtain ⟨a,ha,hb⟩ := readout
  exact hb.symm.trans (T.respect a (ha.trans h))

private theorem plus_form {D : Type} [CommRing D] (g : ℤ →+* D)
    (a b : I → ℤ) (v : I → D) :
    form g (fun i => a i + b i) v = form g a v + form g b v := by
  simp only [form,map_add,add_mul,Finset.sum_add_distrib]

theorem plus {x x' : L} {y y' : K} (a : T.Reads x y) (b : T.Reads x' y') :
    T.Reads (x+x') (y+y') := by
  obtain ⟨u,hu,ku⟩ := a
  obtain ⟨v,hv,kv⟩ := b
  exact ⟨fun i => u i + v i,by rw [plus_form,hu,hv],by rw [plus_form,ku,kv]⟩

theorem sign (two : (2 : K) = 0) {x : L} {y : K} (a : T.Reads x y) : T.Reads (-x) y := by
  obtain ⟨u,hu,ku⟩ := a
  have twice : y + y = 0 := by rw [← two_mul,two,zero_mul]
  have neg : -y = y := by
    calc _ = -y + 0 := (add_zero _).symm
         _ = -y + (y+y) := by rw [twice]
         _ = y := by ring
  refine ⟨fun i => -u i,?_,?_⟩
  · simp only [form,map_neg,neg_mul,Finset.sum_neg_distrib]
    exact congrArg Neg.neg hu
  · simp only [form,map_neg,neg_mul,Finset.sum_neg_distrib]
    exact (congrArg Neg.neg ku).trans neg

theorem total {J : Type} [Fintype J] (x : J → L) (y : J → K)
    (parts : ∀ j, T.Reads (x j) (y j)) : T.Reads (∑ j, x j) (∑ j, y j) := by
  classical
  have aux (S : Finset J) : T.Reads (∑ j ∈ S, x j) (∑ j ∈ S, y j) := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using T.origin
    | @insert j S h ih =>
      rw [Finset.sum_insert h,Finset.sum_insert h]
      exact T.plus (parts j) ih
  exact aux Finset.univ

end Transfer
end Cyc22Tiny11.Integral
end
