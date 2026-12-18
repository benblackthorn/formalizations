module

public import ConductorDescent.Interval.PentadTwo

/-!
# The price of a lift

Sum the inequalities on all directed edges in a matched pair
of halves. Source and target prices then contribute the two
scalar products with the corresponding populations.
-/

public section

namespace ConductorDescent.Interval.Pentad

open Digits Finset
open scoped Classical

universe u

variable {G : Type u} [Fintype G] [Group G] {π : G →* Two} {A B : G → Fin 5}
  {t : G} {y : Two}

private theorem least {P : Pair → Prop} {L : List Pair} (z : Pair) (h : P z)
    (valid : ∀ q ∈ L, P q) (x y : Row) :
    ∃ q, P q ∧ L.foldr (fun p n => min (fee p x y) n) (fee z x y) = fee q x y := by
  induction L with
  | nil => exact ⟨z,h,rfl⟩
  | cons a l ih =>
    obtain ⟨q,e,r⟩ := ih (fun p hp => valid p (List.mem_cons_of_mem _ hp))
    rw [List.foldr_cons,r]
    rcases le_total (fee a x y) (fee q x y) with le | le
    · exact ⟨a,valid a (by simp),min_eq_left le⟩
    exact ⟨q,e,min_eq_right le⟩

theorem attain {c : Cover} (h : verified c = true) (x y : Row) :
    ∃ q, Covers c.weight q ∧ best c x y = fee q x y := by
  simp only [verified,List.all_eq_true,decide_eq_true_eq] at h
  exact least _ (h c.first (by simp)) (fun p hp => h p (List.mem_cons_of_mem _ hp)) x y

theorem line_sum (π : G →* Two) (A : G → Fin 5) (y : Two) (w : Row) :
    (∑ x with π x = y, w.get (A x)) = w.dot (line π A y) := by
  rw [Row.dot_sum,← sum_fiberwise (univ.filter fun x => π x = y) A]
  refine sum_congr rfl fun i _ => ?_
  have eq : (line π A y).get i =
      ((univ.filter fun x => π x = y).filter fun x => A x = i).card := by
    rw [line,Row.get_ofFn,table,population]
    exact congrArg card (by ext; simp [sites,and_comm])
  rw [eq,mul_comm,← smul_eq_mul,← sum_const]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

private theorem right_sum (π : G →* Two) (A : G → Fin 5) (y : Two) (t : G) (w : Row) :
    (∑ x with π x = y, w.get (A (x*t))) = w.dot (line π A (y*π t)) := by
  rw [← line_sum]
  exact sum_equiv (Equiv.mulRight t) (fun x => by simp) (fun x _ => rfl)

/-- The weighted differences in one half. -/
@[expose]
noncomputable def value (π : G →* Two) (A : G → Fin 5) (w : Row) (y : Two) (t : G) : ℕ :=
  ∑ x with π x = y, w.get (A x - A (x*t))

/-- The deficit in one half at a single lag. -/
@[expose]
noncomputable def debt (π : G →* Two) (A : G → Fin 5) (w : Row) (q : Pair)
    (y : Two) (t : G) : ℕ :=
  ∑ x with π x = y, shortage w q (A x) (A (x*t))

theorem value_le (π : G →* Two) (A : G → Fin 5) (w : Row) (q : Pair) (y : Two) (t : G) :
    value π A w y t ≤ fee q (line π A y) (line π A (y*π t)) + debt π A w q y t := by
  rw [fee,← line_sum,← right_sum,value,debt,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  unfold shortage; omega

theorem price_bound (π : G →* Two) (A : G → Fin 5) (y : Two) (t : G)
    {c : Cover} (ok : verified c = true) :
    value π A c.weight y t ≤ best c (line π A y) (line π A (y*π t)) := by
  obtain ⟨p,h,e⟩ := attain ok (line π A y) (line π A (y*π t))
  rw [e,fee,← line_sum,← right_sum,value,← sum_add_distrib]
  exact sum_le_sum fun x _ => h _ _

private theorem combined (π : G →* Two) (A : G → Fin 5) (t : G) (w : Row) :
    (∑ i, w.get i * column A t i) = value π A w 1 t + value π A w other t := by
  simp only [column,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,ite_true]
  rw [← sum_fiberwise univ π,sum_two]
  rfl

theorem column_value (π : G →* Two) (A B : G → Fin 5) (t : G) (w : Row) :
    w.dot (columnRow A B t) = value π A w 1 t + value π A w other t +
      (value π B w 1 t + value π B w other t) := by
  simp only [Row.dot_sum,get_columnRow,mul_add,sum_add_distrib,combined π]

theorem price_total {out : Bool} (hy : π t = point out) {c : Cover}
    (ok : verified c = true) (A B : G → Fin 5) :
    c.weight.dot (columnRow A B t) ≤ price c (pack π A) (pack π B) out := by
  rw [column_value π]
  have h := Nat.add_le_add
    (Nat.add_le_add (price_bound π A 1 t ok) (price_bound π A other t ok))
    (Nat.add_le_add (price_bound π B 1 t ok) (price_bound π B other t ok))
  rw [hy,one_mul] at h
  cases out <;> simpa [point,price,pack,twice,add_assoc] using h

end ConductorDescent.Interval.Pentad
