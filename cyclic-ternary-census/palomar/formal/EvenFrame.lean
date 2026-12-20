module

public import SignObstruction
public import NativeCorrelation
public import CensusDefinitions
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

namespace AntipodalParity

open TernaryMate Finset
open scoped BigOperators QuadraticAlgebra

variable {n : ℕ} [NeZero n]
/-- The difference of the two letters in an antipodal column. -/
@[expose] def delta (w : Census.Word n) (t j : ZMod n) : Eis ℤ := letter (w j) - letter (w (j+t))
/-- Multiply a column difference by the conjugate of the shifted difference. -/
@[expose] def product (w : Census.Word n) (t s j : ZMod n) : Eis ℤ :=
  delta w t j * star (delta w t (j+s))

private theorem twice (w : Census.Word n) (t s : ZMod n) (ht : t+t=0) :
    (∑ j, product w t s j) = 2*((lag w s : Eis ℤ) - lag w (s+t)) := by
  classical
  have shift (r : ZMod n) : (∑ j : ZMod n, letter (R := ℤ) (w (j+t)) *
      star (letter (w ((j+t)+r)))) = lag w r := by
    exact Equiv.sum_comp (Equiv.addRight t) (fun j => letter (w j) * star (letter (w (j+r))))
  have a (j : ZMod n) : j+s+t = (j+t)+s := by abel
  have b (j : ZMod n) : j+s = (j+t)+(s+t) := by
    rw [show j+t+(s+t)=j+s+(t+t) by abel,ht,add_zero]
  unfold product delta
  simp only [star_sub,sub_mul,mul_sub,sum_sub_distrib]
  have t1 : (∑ j, letter (R := ℤ) (w (j+t)) * star (letter (w (j+s)))) =
      lag w (s+t) := by
    convert shift (s+t) using 1
    exact sum_congr rfl fun j _ => by rw [← b j]
  have t2 : (∑ j, letter (R := ℤ) (w (j+t)) * star (letter (w (j+s+t)))) =
      lag w s := by simp_rw [a]; exact shift s
  rw [t1,t2]
  have t3 : (∑ j, letter (R := ℤ) (w j) * star (letter (w (j+s+t)))) = lag w (s+t) := by
    simp only [lag, add_assoc]
  rw [t3]
  change (lag w s - lag w (s+t)) - (lag w (s+t) - lag w s) = _
  ring

/-- At site j, use the letter at j+t when its bit is true and the letter at j otherwise. An
antipodal column has one orientation when its two sites share the same bit. -/
@[expose] def orient (w : Census.Word n) (t : ZMod n) (index : ZMod n → ℕ)
    (x : ℕ→Bool) : Census.Word n :=
  fun j => if x (index j) then w (j+t) else w j

omit [NeZero n] in
private theorem delta_step (w : Census.Word n) (t j : ZMod n) (ht : t+t=0) :
    delta w t (j+t) = -delta w t j := by simp [delta,add_assoc,ht]

private theorem no_half_lag {a b : Census.Word n} (h : IsPair a b) (s t : ZMod n)
    (ht : t+t=0) (hs : s≠0) (hst : s+t≠0) (l : List (ZMod n))
    (complete : (l ++ l.map (·+t)).Nodup ∧ (l ++ l.map (·+t)).toFinset=univ) :
    (l.map (product a t s)).sum + (l.map (product b t s)).sum = 0 := by
  have halves (w : Census.Word n) : (∑ j, product w t s j) = 2*(l.map (product w t s)).sum := by
    have same (j : ZMod n) : product w t s (j+t) = product w t s j := by
      simp only [product,show j+t+s=j+s+t by abel,delta_step w t _ ht,star_neg,neg_mul_neg]
    rw [← complete.2,List.sum_toFinset _ complete.1, List.map_append,List.sum_append,
      List.map_map]
    simp only [Function.comp_def,same,two_mul]
  have ha := twice a t s ht
  have hb := twice b t s ht
  rw [halves] at ha hb
  have hh : (2:Eis ℤ)*((l.map (product a t s)).sum+(l.map (product b t s)).sum)=0 := by
    calc
      _ = 2*((lag a s + lag b s : Eis ℤ) - (lag a (s+t) + lag b (s+t))) := by
        rw [mul_add,ha,hb]; ring
      _ = 0 := by rw [h s hs,h (s+t) hst]; ring
  have hr := congrArg QuadraticAlgebra.re hh
  have hi := congrArg QuadraticAlgebra.im hh
  simp only [two_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
    QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero] at hr hi
  apply QuadraticAlgebra.ext <;> simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
    QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero] <;> omega

/-- Select the real or cube-root coordinate of an Eisenstein integer. -/
@[expose] def component (imag : Bool) (v : Eis ℤ) : ℤ := if imag then v.im else v.re

private theorem component_add (i : Bool) (a b : Eis ℤ) :
    component i (a+b)=component i a + component i b := by cases i <;> rfl

omit [NeZero n] in
private theorem component_sum (i : Bool) (g : ZMod n → Eis ℤ) (l : List (ZMod n)) :
    (l.map fun j => component i (g j)).sum = component i (l.map g).sum := by
  induction l with
  | nil => cases i <;> rfl
  | cons j l ih => simp [component_add, ih]

/-- The signed edges for one coordinate of a pooled lag equation. -/
@[expose] def edges (w : Census.Word n) (t s : ZMod n) (idx : ZMod n→ℕ) (l : List (ZMod n))
    (imag : Bool) : Row :=
  l.map fun j => ⟨component imag (product w t s j),idx j,idx (j+s)⟩

omit [NeZero n] in
private theorem signed_edges (w : Census.Word n) (t s : ZMod n) (idx : ZMod n→ℕ) (l : List (ZMod n))
    (imag : Bool) (x : ℕ→Bool) (hi : ∀ j,idx (j+t)=idx j) (ht : t+t=0) :
    signed x (edges w t s idx l imag) =
      component imag (l.map (product (orient w t idx x) t s)).sum := by
  have rot (j : ZMod n) : delta (orient w t idx x) t j =
      if x (idx j) then -delta w t j else delta w t j := by
    simp only [delta,orient,hi,add_assoc,ht,add_zero]
    split <;> simp
  rw [← component_sum]
  unfold signed edges
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply,flips,product,rot]
  by_cases q : x (idx j) = true <;> by_cases r : x (idx (j+s)) = true <;>
    cases imag <;> simp_all [component]

/-- The two-coordinate lag equations for the two oriented frames. -/
@[expose] def system (a b : Census.Word n) (t : ZMod n) (left right : ZMod n→ℕ)
    (lower shifts : List (ZMod n)) : System :=
  shifts.flatMap fun s => [false,true].map fun i =>
    edges a t s left lower i ++ edges b t s right lower i

theorem native_reject {a b : Census.Word n} (t : ZMod n) (left right : ZMod n→ℕ)
    (lower shifts : List (ZMod n)) (ht : t+t=0)
    (complete : (lower ++ lower.map (·+t)).Nodup ∧
        (lower ++ lower.map (·+t)).toFinset=univ)
    (hl : ∀j,left (j+t)=left j) (hr : ∀j,right (j+t)=right j)
    (lags : ∀ s ∈ shifts,s≠0 ∧ s+t≠0) (ss : List Substitution) (ts : List Term)
    (cert : verify (system a b t left right lower shifts) ss ts=true) :
    ∀ x, ¬ IsPair (orient a t left x) (orient b t right x) := by
  intro x hp
  apply no_signs cert
  refine ⟨x,?_⟩
  intro row h
  obtain ⟨s, hs, hi⟩ := List.mem_flatMap.mp h
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hi
  have hv := no_half_lag hp s t ht (lags s hs).1 (lags s hs).2 lower complete
  have add (a b : Row) : signed x (a++b)=signed x a+signed x b := by simp [signed]
  rw [add,signed_edges _ _ _ _ _ _ _ hl ht,signed_edges _ _ _ _ _ _ _ hr ht,
    ← component_add,hv]
  cases i <;> rfl

end AntipodalParity
