module

public import ConductorDescent.Interval.HighWide
public import ConductorDescent.Interval.EvenCapacity
import Mathlib.Tactic.Ring

/-!
# Reading the counts from the quotient

The totals within the two halves combine the quotient lags
at the identity and at the selected involution. The four smaller
parts give the identity lag and a bound at each of its lifts.
-/

public section

namespace ConductorDescent.Interval.High

open ConductorDescent.Interval.Dyadic

open Finset Digits

universe u

variable {p : ℕ} [NeZero p] {Q : Type u} [Fintype Q] [CommGroup Q]
  {a b : Q} {c : Bool}

theorem read (allowed : p = 5 ∨ p = 7) (f : Fin p → ℕ) (d : Fin p) (h : d.val ∈ columns)
    (g : ℕ → ℕ → ℕ) :
    edges p d.val g (wide f) = ∑ i, g (f i) (f (i-d)) := by
  simp only [columns,List.mem_cons,List.not_mem_nil,or_false] at h
  obtain ⟨i,hi⟩ := d
  change i = 1 ∨ i = 2 ∨ i = 3 at h
  rcases allowed with rfl | rfl <;> rcases h with rfl | rfl | rfl <;>
    simp only [Fin.sum_univ_succ,Finset.univ_unique,Finset.sum_singleton] <;> rfl

/-- Four populations, paired according to the order-two quotient. -/
@[expose]
def pack (A : Q → Fin p → ℕ) (a b : Q) : Quad :=
  ((wide (A 1),wide (A a)),(wide (A b),wide (A (a*b))))

theorem read_four (allowed : p = 5 ∨ p = 7) (P : Points a b c) (A : Q → Fin p → ℕ)
    (d : Fin p) (h : d.val ∈ columns) :
    four (edges p d.val (· * ·)) (pack A a b) = mass A 1 d := by
  simp only [four,two,pack,read allowed _ d h,mass,P.sum,mul_one,sum_add_distrib]

theorem read_cap (allowed : p = 5 ∨ p = 7) (P : Points a b c) (A : Q → Fin p → ℕ)
    (d : Fin p) (h : d.val ∈ columns) :
    four (edges p d.val min) (pack A a b) = Even.cap A 1 d := by
  simp only [four,two,pack,read allowed _ d h,Even.cap,P.sum,mul_one,sum_add_distrib]

omit [Fintype Q] [CommGroup Q] [NeZero p] in
private theorem merge (f g : Fin p → ℕ) : (wide f).plus (wide g) = wide (fun i => f i + g i) := by
  apply Row.get_injective
  funext i
  rw [Row.get_plus,get_wide,get_wide,get_wide]
  split <;> simp

theorem read_two (allowed : p = 5 ∨ p = 7) (P : Points a b c) (A : Q → Fin p → ℕ)
    (d : Fin p) (h : d.val ∈ columns) :
    two (edges p d.val (· * ·)) (coarse (pack A a b)) = mass A 1 d + mass A a d := by
  have r : a*b*a = b := by rw [mul_right_comm,P.square,one_mul]
  simp only [coarse,two,pack,merge,read allowed _ d h,mass,P.sum,mul_one,one_mul,P.square,r,
    show b*a = a*b from mul_comm _ _,← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

end ConductorDescent.Interval.High
