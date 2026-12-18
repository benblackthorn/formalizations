module

public import ConductorDescent.Interval.DyadicFold
public import ConductorDescent.Interval.DyadicGroup
public import ConductorDescent.Interval.EvenCapacity
import Mathlib.Tactic.Ring

/-!
# Reading the three tested differences

The quotient elements are ordered as the two pairs `(1,a)`
and `(b,ab)`. Counts within halves pool the lags over 1 and a.
-/

public section

namespace ConductorDescent.Interval.Dyadic

open Finset Digits

universe u

/-- The three differences used in the table test. -/
@[expose]
def Tested (d : Fin 7) : Prop := d = 1 ∨ d = 2 ∨ d = 3

theorem Tested.ne {d : Fin 7} (h : Tested d) : d ≠ 0 := by
  rcases h with rfl | rfl | rfl <;> decide

/-- Select an entry at a tested difference. -/
@[expose]
def read (x : Score) (d : Fin 7) : ℕ :=
  if d = 1 then x.a else if d = 2 then x.b else x.c

theorem fits {x y : Score} {n : ℕ}
    (h : ∀ d, Tested d → (read x d + read y d) % 5 = n) : x.fits y n = true := by
  have a : (x.a + y.a) % 5 = n := h 1 (Or.inl rfl)
  have b : (x.b + y.b) % 5 = n := h 2 (Or.inr (Or.inl rfl))
  have c : (x.c + y.c) % 5 = n := h 3 (Or.inr (Or.inr rfl))
  simp [Score.fits,a,b,c]

theorem room {x y : Score}
    (h : ∀ d, Tested d → read x d ≤ 6 ∨ 7 ≤ read y d) : x.room y = true := by
  have a : x.a ≤ 6 ∨ 7 ≤ y.a := h 1 (Or.inl rfl)
  have b : x.b ≤ 6 ∨ 7 ≤ y.b := h 2 (Or.inr (Or.inl rfl))
  have c : x.c ≤ 6 ∨ 7 ≤ y.c := h 3 (Or.inr (Or.inr rfl))
  simp only [Score.room,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  exact ⟨⟨a,b⟩,c⟩

theorem read_plus (x y : Score) (d : Fin 7) :
    read (x.plus y) d = read x d + read y d := by
  unfold read; split_ifs <;> rfl

private theorem shift (f g : Fin 7 → ℕ) (d : Fin 7) (k : ℕ → ℕ → ℕ) :
    ∑ i, k (f i) (g (i-d)) = ∑ i, k (f (i+d)) (g i) := by
  rw [← Equiv.sum_comp (Equiv.addRight d) (fun i => k (f i) (g (i-d)))]
  simp

private theorem pair_read (x y : Row) {d : Fin 7} (h : Tested d) :
    read (pairs x y) d = ∑ i, x.get i * y.get (i-d) := by
  rw [shift x.get y.get d (· * ·)]
  simp only [Fin.sum_univ_succ,Finset.univ_unique,Finset.sum_singleton,← add_assoc]
  rcases h with rfl | rfl | rfl <;> rfl

private theorem cap_read (x : Row) {d : Fin 7} (h : Tested d) :
    read (capacity x) d = ∑ i, min (x.get i) (x.get (i-d)) := by
  rw [shift x.get x.get d min]
  simp only [Fin.sum_univ_succ,Finset.univ_unique,Finset.sum_singleton,← add_assoc]
  rcases h with rfl | rfl | rfl <;> rfl

variable {Q : Type u} [CommGroup Q] [Fintype Q] {a b : Q} {c : Bool} {d : Fin 7}

/-- Record the four populations in the chosen quotient order. -/
@[expose]
def pack (A : Q → Fin 7 → ℕ) (a b : Q) : Quad :=
  ((Row.ofFn (A 1),Row.ofFn (A a)),(Row.ofFn (A b),Row.ofFn (A (a*b))))

theorem internal_read (p : Points a b c) (A : Q → Fin 7 → ℕ) (h : Tested d) :
    read (internal (pack A a b)) d = mass A 1 d := by
  simp only [internal,within,pack,read_plus,pair_read _ _ h,Row.get_ofFn,mass,p.sum,
    mul_one,sum_add_distrib]

theorem limit_read (p : Points a b c) (A : Q → Fin 7 → ℕ) (h : Tested d) :
    read (limit (pack A a b)) d = Even.cap A 1 d := by
  simp only [limit,pack,read_plus,cap_read _ h,Row.get_ofFn,Even.cap,p.sum,mul_one,
    sum_add_distrib]

theorem across_read (p : Points a b c) (A : Q → Fin 7 → ℕ) (h : Tested d) :
    read (across (pack A a b) c false) d = mass A b d := by
  cases c <;> simp only [across,pack,read_plus,pair_read _ _ h,Row.get_ofFn,mass,p.sum,
    mul_assoc,p.step,Bool.false_eq_true,ite_false,ite_true,one_mul,mul_one,p.square,sum_add_distrib]

theorem within_read (p : Points a b c) (A : Q → Fin 7 → ℕ) (h : Tested d) :
    read (within (coarse (pack A a b))) d = mass A 1 d + mass A a d := by
  have r : a*b*a = b := by rw [mul_right_comm,p.square,one_mul]
  simp only [within,coarse,pack,read_plus,pair_read _ _ h,Row.get_plus,Row.get_ofFn,
    mass,p.sum,mul_one,one_mul,p.square,r,show b*a = a*b from mul_comm _ _,← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

end ConductorDescent.Interval.Dyadic
