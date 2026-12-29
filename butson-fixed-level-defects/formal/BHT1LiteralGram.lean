module

public import BHT1LiteralTower
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import BHC5RemainderStack

public section

/- The rational test vector in this argument is the constant vector 1.
   No field automorphism is applied to a variable tangent array. -/
namespace Butson.TensorScale.Literal

open Butson.SheetMeasure
open Cyclo (twist conjugate intoC rational_slots complex_slots)
open Physical (Gram Balanced)
open scoped ComplexConjugate

variable {I : Type} [Fintype I] {q : ℕ} [NeZero q] {ξ : ℂ}

theorem power_sum_zero (hz : IsPrimitiveRoot ξ q) (z : I → ℂ)
    (ht : ∀ i, z i ^ q = 1) (h : ∑ i, z i = 0) (u : (ZMod q)ˣ) :
    ∑ i, z i ^ (u : ZMod q).val = 0 := by
  have rep (i : I) : ∃ d : ℕ, ξ ^ d = z i := by
    obtain ⟨d,_,e⟩ := hz.eq_pow_of_pow_eq_one (ht i)
    exact ⟨d,e⟩
  let e : I → ℕ := fun i => Classical.choose (rep i)
  have read (i : I) : ξ ^ e i = z i := Classical.choose_spec (rep i)
  have rational := (rational_slots hz e (fun _ => 1)).mp (by
    simpa only [read,map_one,mul_one] using h)
  have all := (complex_slots hz e (fun _ => 1)).mpr (by
    intro n
    simpa only [map_sum,map_zero,map_mul,map_one] using congrArg intoC (rational n))
  have each (i : I) : conjugate ξ u ^ e i = z i ^ (u : ZMod q).val := by
    unfold conjugate
    rw [← pow_mul,Nat.mul_comm,pow_mul,read]
  simpa only [each,mul_one] using all u

variable [DecidableEq I]

theorem flat_power {x : ℂ} (h : x * conj x = 1) (n : ℕ) :
    x ^ n * conj (x ^ n) = 1 := by
  rw [map_pow,← mul_pow,h,one_pow]

theorem powered_gram (hz : IsPrimitiveRoot ξ q) {P : I → I → ℂ}
    (ht : ∀ i j, P i j ^ q = 1) (flat : ∀ i j, P i j * conj (P i j) = 1)
    (h : Gram P) (u : (ZMod q)ˣ) : Gram (fun i j => P i j ^ (u : ZMod q).val) := by
  intro i k
  by_cases e : i = k
  · subst k
    have diag (j : I) := flat_power (flat i j) (u : ZMod q).val
    rw [ite_eq_left rfl]
    calc
      _ = ∑ _j : I, (1 : ℂ) := Finset.sum_congr rfl fun j _ => diag j
      _ = _ := by simp
  rw [ite_eq_right e]
  have orth := power_sum_zero hz (fun j => P i j * conj (P k j)) (by
    intro j
    rw [mul_pow,← map_pow,ht,ht,map_one,mul_one]) ((h i k).trans (ite_eq_right e)) u
  simpa only [mul_pow,map_pow] using orth

theorem all_balanced (hz : IsPrimitiveRoot ξ q) {H : Matrix I I ℂ}
    (ht : ∀ i j, H i j ^ q = 1) (h : Balanced H) (u : (ZMod q)ˣ) :
    Balanced (twist H u) :=
  ⟨fun i j => flat_power (h.flat i j) (u : ZMod q).val,
   powered_gram hz (P := fun i j => H i j) ht h.flat h.rows u,
   powered_gram hz (P := fun i j => H j i) (fun i j => ht j i)
     (fun i j => h.flat j i) h.cols u⟩

end Butson.TensorScale.Literal
